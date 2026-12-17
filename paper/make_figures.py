#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/main.tex as vector PDFs.

Run from the repository root (needs NumPy and Matplotlib):

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

The script recounts the charged contexts of every order in witnesses/ and baselines/, recomputes
the lower bound, compares the five Lean rank tables with the JSON witnesses, and repeats the
enumeration of all 8! binary (2,3,2) orders. It stops on any disagreement with the numbers printed
in the paper. Only the annealing results for the product lifts are read from text (AUDIT.md),
because the archive holds no order files for them. Figures are drawn at their placed width
(6.50 in), so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import json
import re
from itertools import permutations
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.ticker import NullFormatter, NullLocator  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
LEAN_PATH = ROOT / "lean" / "DnaMinimizerCerts" / "Witnesses.lean"
AUDIT_PATH = ROOT / "AUDIT.md"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"

# Numbers printed in the paper: (k, w) -> (witness file, lower bound, baseline count, our count)
PAPER = {
    (3, 2): ("dna_4_3_2_exact_616.json", 616, 624, 616),
    (4, 3): ("dna_4_4_3_exact_7024.json", 7_024, 7_162, 7_024),
    (5, 2): ("dna_4_5_2_exact_9364.json", 9_364, 9_408, 9_364),
    (5, 4): ("dna_4_5_4_best87385.json", 87_384, 87_999, 87_385),
    (6, 5): ("dna_4_6_5_chunk2.json", 1_143_904, 1_153_752, 1_143_921),
}
# Cycle counts printed in the paper: cycle length n = w + k -> {period: number of cycles}
PAPER_CYCLES = {
    5: {1: 4, 5: 204},
    7: {1: 4, 7: 2_340},
    9: {1: 4, 3: 20, 9: 29_120},
    11: {1: 4, 11: 381_300},
}
# Table of the single excess cycle: (left 5-mer, rank, charged)
PAPER_DEFECT = [
    ("AAAGA", 861, 0), ("AAGAG", 160, 0), ("AGAGA", 153, 1),
    ("GAGAA", 85, 0), ("AGAAG", 740, 0), ("GAAGA", 246, 0),
    ("AAGAA", 12, 1), ("AGAAA", 624, 1), ("GAAAG", 524, 1),
]
# Self-product lifts of binary orders, gaps above the bound for w >= 3
PAPER_LIFT_GAPS = {(4, 3): 2, (5, 4): 66, (6, 5): 848}

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Data check failed: {message}")


# ---------------------------------------------------------------- counting

def window_picks(rank: np.ndarray, sigma: int, k: int, w: int) -> np.ndarray:
    """Leftmost position of the smallest rank, for every window of w + k - 1 letters."""
    windows = np.arange(sigma ** (w + k - 1))
    best = rank[windows // sigma ** (w - 1)]
    pick = np.zeros(windows.size, dtype=np.int64)
    for i in range(1, w):
        here = rank[(windows // sigma ** (w - 1 - i)) % sigma ** k]
        pick[here < best] = i
        best = np.minimum(best, here)
    return pick


def charged_flags(rank: np.ndarray, sigma: int, k: int, w: int) -> np.ndarray:
    """One Boolean per context of w + k letters: f(W0) != f(W1) + 1."""
    pick = window_picks(rank, sigma, k, w)
    contexts = np.arange(sigma ** (w + k))
    return pick[contexts // sigma] != pick[contexts % sigma ** (w + k - 1)] + 1


def mobius(n: int) -> int:
    result, p = 1, 2
    while n > 1:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            result = -result
        p += 1
    return result


def primitive_cycles(sigma: int, d: int) -> int:
    """L_sigma(d): cyclic classes of primitive words of length d."""
    total = sum(mobius(e) * sigma ** (d // e) for e in range(1, d + 1) if d % e == 0)
    require(total % d == 0, f"L_{sigma}({d}) is an integer")
    return total // d


def lower_bound(sigma: int, k: int, w: int) -> int:
    n = w + k
    return sum(primitive_cycles(sigma, d) * -(-d // w) for d in range(1, n + 1) if n % d == 0)


def rotation_classes(flags: np.ndarray, sigma: int, n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Smallest member, size and number of charged contexts of every rotation class."""
    top = sigma ** (n - 1)
    rotated = np.arange(sigma ** n)
    smallest = rotated.copy()
    for _ in range(n - 1):
        rotated = (rotated % top) * sigma + rotated // top
        np.minimum(smallest, rotated, out=smallest)
    sizes = np.bincount(smallest)
    charged = np.bincount(smallest[flags], minlength=sizes.size)
    members = np.flatnonzero(sizes)
    return members, sizes[members], charged[members]


def word(value: int, length: int) -> str:
    return "".join("ACGT"[(value // 4 ** (length - 1 - i)) % 4] for i in range(length))


# ---------------------------------------------------------------- repository data

def load_rank(path: Path, k: int, w: int, count: int) -> np.ndarray:
    data = json.loads(path.read_text(encoding="utf-8"))
    require((data["sigma"], data["k"], data["w"]) == (4, k, w), f"{path.name}: parameters")
    require(data["claimed_charged"] == count, f"{path.name}: stored count")
    rank = np.array(data["rank"], dtype=np.int64)
    require(rank.size == 4 ** k and np.array_equal(np.sort(rank), np.arange(4 ** k)),
            f"{path.name}: rank array is a bijection")
    return rank


def lean_rank(text: str, k: int, w: int) -> np.ndarray:
    """Leaves of the Lean rank tree, from left to right."""
    name = f"rankTree_4_{k}_{w}"
    if (k, w) == (6, 5):
        combined = f"def {name} : BinTree := N (N {name}_q0 {name}_q1) (N {name}_q2 {name}_q3)"
        require(combined in text, f"{name}: order of the four subtrees")
        names = [f"{name}_q{i}" for i in range(4)]
    else:
        names = [name]
    leaves: list[int] = []
    for tree in names:
        match = re.search(rf"^(?:private )?def {tree} : BinTree := (.+)$", text, re.MULTILINE)
        require(match is not None, f"{tree} exists in {LEAN_PATH.name}")
        leaves += [int(leaf) for leaf in re.findall(r"\(L (\d+)\)", match.group(1))]
    return np.array(leaves, dtype=np.int64)


def lift_gaps() -> dict[tuple[int, int], int]:
    """Smallest gaps that the annealing search over self-product lifts reached (AUDIT.md)."""
    text = AUDIT_PATH.read_text(encoding="utf-8")
    match = re.search(r"minimum gaps of `\+(\d+)`, `\+(\d+)`, and `\+(\d+)`", text)
    require(match is not None, "AUDIT.md records the three product-lift gaps")
    gaps = dict(zip([(4, 3), (5, 4), (6, 5)], map(int, match.groups())))
    require(gaps == PAPER_LIFT_GAPS, "product-lift gaps printed in the paper")
    return gaps


def enumerate_binary_lifts() -> tuple[int, int]:
    """Exact binary (2,3,2) orders among all 8!, and those whose self-product lift is exact on DNA."""
    kmers = np.arange(64)
    letters = [(kmers // 16) % 4, (kmers // 4) % 4, kmers % 4]
    low = sum((x & 1) << (2 - i) for i, x in enumerate(letters))
    high = sum((x >> 1) << (2 - i) for i, x in enumerate(letters))
    binary_bound = lower_bound(2, 3, 2)
    require(binary_bound == 20, "binary (2,3,2) bound is 20 of 32 contexts")
    exact = lifted = 0
    for order in permutations(range(8)):
        binary = np.array(order, dtype=np.int64)
        if charged_flags(binary, 2, 3, 2).sum() == binary_bound:
            exact += 1
            lifted += int(charged_flags(8 * binary[low] + binary[high], 4, 3, 2).sum() == 616)
    return exact, lifted


def check_defect(rank: np.ndarray, flags: np.ndarray, cycle: int) -> list[int]:
    """Compare the excess cycle with the paper and return the sampled positions."""
    require(word(cycle, 9) == "AAAGAGAAG", "excess cycle is AAAGAGAAG")
    letters = word(cycle, 9)
    rows = []
    for p in range(9):
        context = letters[p:] + letters[:p]
        value = int("".join(str("ACGT".index(c)) for c in context), 4)
        rows.append((context[:5], int(rank[value // 4 ** 4]), int(flags[value])))
    require(rows == PAPER_DEFECT, "table of the excess cycle")
    ranks = [row[1] for row in rows]
    ordered_picks = [min(range(p, p + 4), key=lambda q: ranks[q % 9]) % 9 for p in range(9)]
    require(ordered_picks == [3, 3, 3, 6, 6, 6, 6, 1, 2], "ordered window selections in Table 4")
    picks = set(ordered_picks)
    require(picks == {1, 2, 3, 6}, "sampled positions in the excess cycle")
    return sorted(picks)


def load_and_check() -> dict:
    lean_text = LEAN_PATH.read_text(encoding="utf-8")
    lifts = lift_gaps()
    rows = []
    defect: dict = {}
    for (k, w), (name, bound, baseline_count, our_count) in PAPER.items():
        n = w + k
        require(lower_bound(4, k, w) == bound, f"({k},{w}): lower bound")
        periods = {d: primitive_cycles(4, d) for d in range(1, n + 1) if n % d == 0}
        require(periods == PAPER_CYCLES[n], f"({k},{w}): cycle counts")
        ours = load_rank(ROOT / "witnesses" / name, k, w, our_count)
        baseline = load_rank(ROOT / "baselines" / f"greedymini_lift_4_{k}_{w}.json", k, w, baseline_count)
        require(np.array_equal(lean_rank(lean_text, k, w), ours), f"({k},{w}): Lean table equals the JSON witness")

        histograms = {}
        for label, rank, count in (("ours", ours, our_count), ("baseline", baseline, baseline_count)):
            flags = charged_flags(rank, 4, k, w)
            require(int(flags.sum()) == count, f"({k},{w}) {label}: recount")
            members, sizes, charged = rotation_classes(flags, 4, n)
            for d, expected in periods.items():
                require(int((sizes == d).sum()) == expected, f"({k},{w}): cycles of length {d}")
            excess = charged - -(-sizes // w)
            require(excess.min() >= 0 and excess.sum() == count - bound, f"({k},{w}) {label}: cycle excess")
            require(not excess[sizes <= w].any(), f"({k},{w}) {label}: cycles no longer than w are tight")
            print(f"({k},{w}) {label}: {count} charged, gap {count - bound}, "
                  f"{int((excess > 0).sum())} cycles above their bound")
            if (k, w) == (5, 4):
                histograms[label] = np.bincount(charged[sizes == 9])
                if label == "ours":
                    loose = members[excess > 0]
                    require(loose.size == 1, "one excess cycle at (5,4)")
                    defect["picks"] = check_defect(rank, flags, int(loose[0]))
        if histograms:
            require(histograms["ours"].tolist() == [0, 0, 0, 29_119, 1], "nine-cycles of the (5,4) witness")
            defect["histograms"] = histograms
        rows.append({"k": k, "w": w, "bound": bound, "baseline": baseline_count - bound,
                     "ours": our_count - bound, "lift": lifts.get((k, w), 0)})
    require(enumerate_binary_lifts() == (3_668, 1_872), "8! enumeration: 3,668 exact orders, 1,872 exact lifts")
    print("8! enumeration: 3,668 exact binary (2,3,2) orders, 1,872 lift to 616")
    return {"rows": rows, "defect": defect}


# ---------------------------------------------------------------- figures

def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    total_width, total_height = fig.get_size_inches()
    return fig.add_axes([left / total_width, bottom / total_height, width / total_width, height / total_height])


def faint_grid(ax, axis: str) -> None:
    ax.grid(True, axis=axis, color=GRID, alpha=0.25, linewidth=0.5, linestyle=(0, (3, 3)))


def draw_gaps(rows: list[dict]):
    fig = plt.figure(figsize=(WIDTH, 3.10))
    x = np.arange(len(rows))
    series = [
        ("baseline", "Pinned GreedyMini lift", -0.25, ORANGE, "s", ORANGE),
        ("lift", "Best self-product lift found", 0.0, VERMILLION, "o", "white"),
        ("ours", "Native order (this paper)", 0.25, BLUE, "D", BLUE),
    ]

    left = add_axes_inches(fig, 0.60, 0.62, 3.45, 1.90)
    for key, label, shift, color, marker, face in series:
        values = [row[key] for row in rows]
        left.vlines(x + shift, 0, values, color=color, linewidth=1.2)
        left.plot(x + shift, values, linestyle="none", marker=marker, markersize=5, label=label,
                  markerfacecolor=face, markeredgecolor=color, markeredgewidth=1.1, clip_on=False)
        for position, value in zip(x + shift, values):
            left.annotate(f"{value:,}", (position, value), xytext=(0, 5), textcoords="offset points",
                          ha="center", va="bottom")
    left.set_yscale("symlog", linthresh=1, linscale=0.6)
    left.set_ylim(0, 40_000)
    left.set_yticks([0, 1, 10, 100, 1_000, 10_000], ["0", "1", "10", "100", "1,000", "10,000"])
    left.yaxis.set_minor_locator(NullLocator())
    left.set_xlim(-0.55, len(rows) - 0.45)
    left.set_xticks(x, [f"({row['k']}, {row['w']})\n{row['bound']:,}" for row in rows])
    left.set_xlabel("(k, w), with the lower bound C(4, k, w) below")
    left.set_title("(a) Charged contexts above the bound", loc="left")
    faint_grid(left, "y")

    right = add_axes_inches(fig, 4.55, 0.62, 1.87, 1.90)
    for key, _, shift, color, _, face in series:
        values = [100 * row[key] / row["bound"] for row in rows]
        right.bar(x + shift, values, width=0.24, facecolor=face, edgecolor=color, linewidth=0.8)
        if key == "baseline":
            for position, value in zip(x, values):
                right.annotate(f"{value:.2f}", (position, value), xytext=(0, 3), textcoords="offset points",
                               ha="center", va="bottom")
    right.set_ylim(0, 2.3)
    right.set_yticks([0, 0.5, 1.0, 1.5, 2.0], ["0", "0.5", "1.0", "1.5", "2.0"])
    right.set_xlim(-0.55, len(rows) - 0.45)
    right.set_xticks(x, [f"({row['k']}, {row['w']})" for row in rows])
    right.set_xlabel("(k, w)")
    right.set_title("(b) Excess as % of the bound", loc="left")
    faint_grid(right, "y")

    handles, labels = left.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.0), ncol=3, frameon=False,
               handletextpad=0.4, columnspacing=1.6)
    return fig


def draw_defect(defect: dict):
    fig = plt.figure(figsize=(WIDTH, 2.95))
    picks = defect["picks"]

    left = add_axes_inches(fig, 0.90, 0.50, 2.95, 2.15)
    for position, (_, rank, charged) in enumerate(PAPER_DEFECT):
        if charged:
            left.axhspan(position - 0.45, position + 0.45, color=ORANGE, alpha=0.28, linewidth=0)
            left.text(1_215, position, "charged", ha="right", va="center")
        sampled = position in picks
        left.hlines(position, 0, rank, color=BLUE, linewidth=1.1)
        left.plot(rank, position, marker="o", markersize=5.5, markeredgecolor=BLUE, markeredgewidth=1.1,
                  markerfacecolor=BLUE if sampled else "white")
        left.annotate(str(rank), (rank, position), xytext=(6, 0), textcoords="offset points", ha="left", va="center")
    left.set_xlim(0, 1_230)
    left.set_xticks([0, 250, 500, 750, 1_000], ["0", "250", "500", "750", "1,000"])
    left.set_ylim(8.6, -0.6)
    left.set_yticks(range(9), [f"{p}  {row[0]}" for p, row in enumerate(PAPER_DEFECT)])
    left.tick_params(axis="y", length=0)
    left.set_xlabel("Rank of the 5-mer (filled: sampled in this cycle)")
    left.set_title("(a) Cycle AAAGAGAAG, position and 5-mer", loc="left")

    right = add_axes_inches(fig, 4.50, 0.50, 1.90, 2.15)
    histograms = defect["histograms"]
    top = max(len(values) for values in histograms.values()) - 1
    categories = np.arange(3, top + 1)
    for key, label, shift, color in (("ours", "Native order", -0.19, BLUE),
                                     ("baseline", "GreedyMini lift", 0.19, ORANGE)):
        counts = [int(histograms[key][c]) if c < len(histograms[key]) else 0 for c in categories]
        widths = [max(count - 0.7, 0) for count in counts]
        right.barh(categories + shift, widths, left=0.7, height=0.34, color=color, label=label)
        for position, count in zip(categories + shift, counts):
            right.annotate(f"{count:,}", (max(count, 0.7), position), xytext=(3, 0), textcoords="offset points",
                           ha="left", va="center")
    right.set_xscale("log")
    right.set_xlim(0.7, 600_000)
    right.set_xticks([1, 100, 10_000], ["1", "100", "10,000"])
    right.xaxis.set_minor_locator(NullLocator())
    right.xaxis.set_minor_formatter(NullFormatter())
    right.set_yticks(categories, [str(c) for c in categories])
    right.set_ylim(top + 1.35, 2.5)
    right.set_xlabel("Number of nine-cycles")
    right.set_ylabel("Charged contexts per cycle")
    right.set_title("(b) All 29,120 nine-cycles", loc="left")
    right.legend(loc="lower right", frameon=False, handlelength=1.0, handletextpad=0.5, borderaxespad=0.1)
    faint_grid(right, "x")
    return fig


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises if the font is missing

    data = load_and_check()
    OUT.mkdir(parents=True, exist_ok=True)
    for name, fig in (("fig1_bound_gaps", draw_gaps(data["rows"])),
                      ("fig2_excess_cycle", draw_defect(data["defect"]))):
        path = OUT / f"{name}.pdf"
        fig.savefig(path, metadata={"CreationDate": None})
        print(f"wrote {path.relative_to(ROOT)}")
        if args.png:
            fig.savefig(path.with_suffix(".png"), dpi=300)
        plt.close(fig)


if __name__ == "__main__":
    main()

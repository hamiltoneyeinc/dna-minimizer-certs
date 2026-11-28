#!/usr/bin/env python3
"""verifier_v2.py - independent blind Verifier V2 for Pillar #3 C1'.

Exact DNA/alphabet k-mer minimizer density and the Kille et al. lower bound
(PMC11676336). Python 3.12, standard library only.

Usage
  python3 verifier_v2.py --self-test
  python3 verifier_v2.py --verify JSON_FILE

--verify input (strict JSON, exactly one payload key):
  minimizer  {"sigma": int, "k": int, "w": int, "rank": [int, ...],
              "claimed_charged": int (optional)}
  forward    {"sigma": int, "k": int, "w": int, "forward_picks": [int, ...],
              "claimed_charged": int (optional)}
  An optional "mode" key ("minimizer" | "forward") must agree with the
  payload key. Unknown keys, duplicate keys, booleans, floats, strings and
  NaN/Infinity are rejected.

--verify output (one JSON object on stdout; diagnostics go to stderr):
  {"valid", "mode", "sigma", "k", "w", "charged", "total", "c_bound",
   "matches_bound", "claimed_matches", "g_prime_num", "g_prime_den"}
  matches_bound   = (charged == c_bound): the scheme attains C_bound exactly.
  g_prime_num/den = reduced fraction g' = max(g(w, k), g(w, k')).
  A charged count below the proven lower bound g' makes the input invalid.
  Exit 0 iff valid and (no claim or charged == claimed_charged), else 1.

Frozen conventions
  * k-mer s = (s_0..s_{k-1}) -> y(s) = sum_i s_i * sigma**(k-1-i).
  * B_k edge u -> v iff v = (u % sigma**(k-1)) * sigma + c, 0 <= c < sigma.
  * A context is w+1 consecutive k-mers (w+k characters). W0 is its first
    window of w k-mers and W1 its last window of w k-mers.
  * Minimizer: smaller rank wins; the leftmost position wins ties.
  * Windows of w+k-1 characters are indexed big-endian, like k-mers.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction

# Guard against absurd parameters (only reachable in minimizer mode, where w
# is not bounded by the payload length).
MAX_W_PLUS_K = 4096

PAYLOAD_KEYS = {"minimizer": "rank", "forward": "forward_picks"}
ALLOWED_KEYS = frozenset(
    {"sigma", "k", "w", "rank", "forward_picks", "claimed_charged", "mode"}
)
RESULT_KEYS = (
    "valid", "mode", "sigma", "k", "w", "charged", "total", "c_bound",
    "matches_bound", "claimed_matches", "g_prime_num", "g_prime_den",
)

# (sigma, k, w), exact C_bound, sigma**(w+k)
FROZEN_KILLE = (
    ((2, 5, 2), 74, 128),
    ((4, 3, 2), 616, 1024),
    ((4, 4, 3), 7024, 16384),
    ((4, 5, 2), 9364, 16384),
    ((4, 5, 4), 87384, 262144),
    ((4, 6, 5), 1143904, 4194304),
)

# (sigma, k, w), charged, total  for rank[y] = (5*y + 3) % 4**k
FROZEN_ARITHMETIC = (
    ((4, 3, 2), 706, 1024),
    ((4, 4, 3), 8673, 16384),
)


class SpecError(ValueError):
    """The input violates the frozen C1' specification."""


# --------------------------------------------------------------------------
# Validation
# --------------------------------------------------------------------------

def _is_exact_int(value: object) -> bool:
    """True only for real ints. bool (an int subclass), floats, str: False."""
    return type(value) is int


def _pow_capped(base: int, exp: int, cap: int) -> int | None:
    """Return base**exp if it is <= cap, else None. Never builds huge ints."""
    value = 1
    for _ in range(exp):
        value *= base
        if value > cap:
            return None
    return value


def validate_params(sigma: object, k: object, w: object) -> None:
    for name, value in (("sigma", sigma), ("k", k), ("w", w)):
        if not _is_exact_int(value):
            raise SpecError(
                f"{name} must be an exact integer, got {type(value).__name__}"
            )
    if sigma < 2:
        raise SpecError(f"sigma must be >= 2, got {sigma}")
    if k < 1:
        raise SpecError(f"k must be >= 1, got {k}")
    if w < 2:
        raise SpecError(f"w must be >= 2, got {w}")
    if w + k > MAX_W_PLUS_K:
        raise SpecError(f"w + k = {w + k} exceeds verifier limit {MAX_W_PLUS_K}")


def validate_rank(rank: object, sigma: int, k: int) -> int:
    """Require a strict bijection rank: {0..sigma^k-1} -> {0..sigma^k-1}."""
    if type(rank) is not list:
        raise SpecError(f"rank must be a JSON array, got {type(rank).__name__}")
    size = _pow_capped(sigma, k, len(rank))
    if size != len(rank):
        expected = f" = {size}" if size is not None else ""
        raise SpecError(f"rank length {len(rank)} != sigma**k{expected}")
    seen = bytearray(size)
    for i, value in enumerate(rank):
        if not _is_exact_int(value):
            raise SpecError(
                f"rank[{i}] is not an exact integer (type {type(value).__name__})"
            )
        if not 0 <= value < size:
            raise SpecError(f"rank[{i}] = {value} is outside 0..{size - 1}")
        if seen[value]:
            raise SpecError(f"rank[{i}] = {value} is a duplicate value")
        seen[value] = 1
    return size


def validate_forward_picks(picks: object, sigma: int, k: int, w: int) -> int:
    """Require length sigma^(w+k-1) and every entry an exact int in 0..w-1."""
    if type(picks) is not list:
        raise SpecError(
            f"forward_picks must be a JSON array, got {type(picks).__name__}"
        )
    size = _pow_capped(sigma, w + k - 1, len(picks))
    if size != len(picks):
        expected = f" = {size}" if size is not None else ""
        raise SpecError(
            f"forward_picks length {len(picks)} != sigma**(w+k-1){expected}"
        )
    for i, value in enumerate(picks):
        if not _is_exact_int(value):
            raise SpecError(
                f"forward_picks[{i}] is not an exact integer "
                f"(type {type(value).__name__})"
            )
        if not 0 <= value < w:
            raise SpecError(f"forward_picks[{i}] = {value} is outside 0..{w - 1}")
    return size


# --------------------------------------------------------------------------
# Primary method: exact general-w de Bruijn identity
# --------------------------------------------------------------------------

def charged_minimizer_debruijn(sigma: int, k: int, w: int, rank: list[int]) -> int:
    """N_charged = sigma^(w+k) - sum_y sum_{j=1}^{w-1} L_j(y) * R_{w-j}(y).

    L_j(y): length-j walks x_0..x_j in B_k with x_j = y and
            rank[x_i] > rank[y] for 0 <= i < j   (strict: leftmost tie-break).
    R_t(y): length-t walks x_0..x_t in B_k with x_0 = y and
            rank[x_i] >= rank[y] for 1 <= i <= t.
    Both are counted with pruned frontier DPs (backward for L, forward for R).
    """
    n_kmers = sigma ** k
    hi = sigma ** (k - 1)  # place value of s_0
    # Successors of u depend on u % hi; predecessors of v depend on v // sigma.
    succ_groups = [tuple(r * sigma + c for c in range(sigma)) for r in range(hi)]
    pred_groups = [tuple(c * hi + q for c in range(sigma)) for q in range(hi)]

    noncharged = 0
    for y in range(n_kmers):
        ry = rank[y]

        # L_j(y): walk backwards from y through nodes ranked strictly above y.
        left = [0] * w
        frontier = {y: 1}
        for j in range(1, w):
            nxt = {}
            get = nxt.get
            for v, cnt in frontier.items():
                for u in pred_groups[v // sigma]:
                    if rank[u] > ry:
                        nxt[u] = get(u, 0) + cnt
            if not nxt:
                break
            left[j] = sum(nxt.values())
            frontier = nxt
        if left[1] == 0:
            continue  # every L_j(y) is 0

        # R_t(y): walk forwards from y through nodes ranked at or above y.
        right = [0] * w
        frontier = {y: 1}
        for t in range(1, w):
            nxt = {}
            get = nxt.get
            for u, cnt in frontier.items():
                for v in succ_groups[u % hi]:
                    if rank[v] >= ry:
                        nxt[v] = get(v, 0) + cnt
            if not nxt:
                break
            right[t] = sum(nxt.values())
            frontier = nxt

        noncharged += sum(left[j] * right[w - j] for j in range(1, w))

    return sigma ** (w + k) - noncharged


# --------------------------------------------------------------------------
# Secondary paths (self-test cross-checks only; never the primary method)
# --------------------------------------------------------------------------

def charged_minimizer_bruteforce(sigma: int, k: int, w: int, rank: list[int]) -> int:
    """Direct enumeration of all sigma^(w+k) contexts (small cases only)."""
    n = w + k
    n_kmers = sigma ** k
    pw = [sigma ** (n - k - i) for i in range(w + 1)]
    charged = 0
    for ctx in range(sigma ** n):
        r = [rank[(ctx // pw[i]) % n_kmers] for i in range(w + 1)]
        p0 = min(range(0, w), key=r.__getitem__)      # min() keeps leftmost
        p1 = min(range(1, w + 1), key=r.__getitem__)
        if p0 != p1:
            charged += 1
    return charged


def minimizer_to_forward_picks(sigma: int, k: int, w: int, rank: list[int]) -> list[int]:
    """Leftmost-argmin pick of every (w+k-1)-character window."""
    n = w + k - 1
    n_kmers = sigma ** k
    pw = [sigma ** (n - k - i) for i in range(w)]
    picks = []
    for win in range(sigma ** n):
        r = [rank[(win // pw[i]) % n_kmers] for i in range(w)]
        picks.append(min(range(w), key=r.__getitem__))
    return picks


def charged_forward_bruteforce(sigma: int, k: int, w: int, picks: list[int]) -> tuple[int, int]:
    """Direct per-context evaluation of the forward criterion."""
    n = w + k - 1
    m = sigma ** n
    charged = violations = 0
    for ctx in range(sigma ** (n + 1)):
        p0 = picks[ctx // sigma]
        p1 = picks[ctx % m]
        if p0 != p1 + 1:
            charged += 1
        if p1 + 1 < p0:
            violations += 1
    return charged, violations


# --------------------------------------------------------------------------
# General forward scheme
# --------------------------------------------------------------------------

def charged_forward(sigma: int, k: int, w: int, picks: list[int]) -> tuple[int, int, dict | None]:
    """Count charged contexts and forward-monotonicity violations.

    Context C (w+k chars): W0 = C // sigma, W1 = C % sigma^(w+k-1).
    Charged iff picks[W0] != picks[W1] + 1.
    Forward iff picks[W1] + 1 >= picks[W0] on every context.
    Contexts are grouped by their shared middle b (w+k-2 chars): W0 = c0*m + b,
    W1 = b*sigma + c.
    """
    n = w + k - 1
    m = sigma ** (n - 1)
    charged = 0
    violations = 0
    example = None
    for b in range(m):
        base = b * sigma
        block = picks[base: base + sigma]  # picks of every W1 that follows b
        counts: dict[int, int] = {}
        for p in block:
            counts[p] = counts.get(p, 0) + 1
        bmin = min(block)
        for c0 in range(sigma):
            a = c0 * m + b
            p0 = picks[a]
            charged += sigma - counts.get(p0 - 1, 0)
            if bmin + 1 < p0:
                for c, p1 in enumerate(block):
                    if p1 + 1 < p0:
                        violations += 1
                        if example is None:
                            example = {
                                "context": a * sigma + c, "w0": a, "w1": base + c,
                                "pick_w0": p0, "pick_w1": p1,
                            }
    return charged, violations, example


# --------------------------------------------------------------------------
# Kille et al. lower bound (exact integers)
# --------------------------------------------------------------------------

def _factorize(n: int) -> dict[int, int]:
    if n < 1:
        raise ValueError(f"cannot factorize {n}")
    factors: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def _divisors(n: int) -> list[int]:
    divs = [1]
    for p, e in _factorize(n).items():
        divs = [d * p ** i for d in divs for i in range(e + 1)]
    return sorted(divs)


def _mobius(n: int) -> int:
    factors = _factorize(n)
    if any(e > 1 for e in factors.values()):
        return 0
    return -1 if len(factors) % 2 else 1


def lyndon_count(sigma: int, d: int) -> int:
    """L_sigma(d) = (1/d) * sum_{e | d} mu(e) * sigma^(d/e), exact."""
    total = 0
    for e in _divisors(d):
        mu = _mobius(e)
        if mu:
            total += mu * sigma ** (d // e)
    quotient, remainder = divmod(total, d)
    if remainder:
        raise ArithmeticError(f"L_{sigma}({d}) is not an integer")
    return quotient


def c_bound(sigma: int, k: int, w: int) -> int:
    """C_bound = sum_{d | (w+k)} L_sigma(d) * ceil(d / w)."""
    return sum(lyndon_count(sigma, d) * (-(-d // w)) for d in _divisors(w + k))


def k_prime(k: int, w: int) -> int:
    """Smallest k' >= k with k' % w == 1 % w."""
    return k + ((1 % w - k) % w)


def g_sigma(sigma: int, k: int, w: int) -> Fraction:
    return Fraction(c_bound(sigma, k, w), sigma ** (w + k))


def g_prime(sigma: int, k: int, w: int) -> Fraction:
    return max(g_sigma(sigma, k, w), g_sigma(sigma, k_prime(k, w), w))


# --------------------------------------------------------------------------
# --verify
# --------------------------------------------------------------------------

def _empty_result() -> dict:
    return {
        "valid": False, "mode": None, "sigma": None, "k": None, "w": None,
        "charged": None, "total": None, "c_bound": None, "matches_bound": False,
        "claimed_matches": None, "g_prime_num": None, "g_prime_den": None,
    }


def verify_obj(obj: object) -> tuple[dict, list[str], int]:
    """Return (result, error messages, exit code) for one parsed JSON value."""
    res = _empty_result()
    errors: list[str] = []
    try:
        if type(obj) is not dict:
            raise SpecError(
                f"top-level JSON value must be an object, got {type(obj).__name__}"
            )
        unknown = sorted(str(key) for key in obj if key not in ALLOWED_KEYS)
        if unknown:
            raise SpecError(f"unknown keys {unknown}; allowed {sorted(ALLOWED_KEYS)}")
        present = [mode for mode, key in PAYLOAD_KEYS.items() if key in obj]
        if len(present) != 1:
            raise SpecError(
                "exactly one of 'rank' (minimizer) or 'forward_picks' (forward) "
                "is required"
            )
        mode = present[0]
        if "mode" in obj and obj["mode"] != mode:
            raise SpecError(f"'mode' = {obj['mode']!r} disagrees with payload ({mode})")
        res["mode"] = mode

        for key in ("sigma", "k", "w"):
            if key not in obj:
                raise SpecError(f"missing required key '{key}'")
        sigma, k, w = obj["sigma"], obj["k"], obj["w"]
        validate_params(sigma, k, w)
        res["sigma"], res["k"], res["w"] = sigma, k, w

        claimed = obj.get("claimed_charged")
        if claimed is not None and (not _is_exact_int(claimed) or claimed < 0):
            raise SpecError("claimed_charged must be a non-negative exact integer")

        payload = obj[PAYLOAD_KEYS[mode]]
        if mode == "minimizer":
            validate_rank(payload, sigma, k)
        else:
            validate_forward_picks(payload, sigma, k, w)

        total = sigma ** (w + k)
        bound = c_bound(sigma, k, w)
        gp = g_prime(sigma, k, w)
        res["total"], res["c_bound"] = total, bound
        res["g_prime_num"], res["g_prime_den"] = gp.numerator, gp.denominator

        if mode == "minimizer":
            charged = charged_minimizer_debruijn(sigma, k, w, payload)
        else:
            charged, violations, example = charged_forward(sigma, k, w, payload)
            if violations:
                errors.append(
                    f"not a forward scheme: {violations} context(s) violate "
                    f"forward_picks[W1] + 1 >= forward_picks[W0]; first: {example}"
                )

        res["charged"] = charged
        res["matches_bound"] = charged == bound
        if claimed is not None:
            res["claimed_matches"] = charged == claimed

        if not 0 <= charged <= total:
            errors.append(f"charged = {charged} is outside 0..{total}")
        elif not errors and charged * gp.denominator < gp.numerator * total:
            errors.append(
                f"charged/total = {charged}/{total} is below the proven Kille "
                f"lower bound g' = {gp}; impossible for a forward scheme"
            )
    except SpecError as exc:
        errors.append(str(exc))
    except Exception as exc:  # never crash; an internal fault is never a pass
        errors.append(f"internal error {type(exc).__name__}: {exc}")

    res["valid"] = not errors
    ok = res["valid"] and res["claimed_matches"] is not False
    return res, errors, 0 if ok else 1


def _reject_constant(name: str) -> None:
    raise SpecError(f"non-finite JSON constant {name} is not allowed")


def _reject_duplicate_keys(pairs: list[tuple[str, object]]) -> dict:
    out: dict = {}
    for key, value in pairs:
        if key in out:
            raise SpecError(f"duplicate JSON key {key!r}")
        out[key] = value
    return out


def _loads_strict(text: str) -> object:
    return json.loads(
        text,
        object_pairs_hook=_reject_duplicate_keys,
        parse_constant=_reject_constant,
    )


def load_json_file(path: str) -> object:
    with open(path, "r", encoding="utf-8") as handle:
        return _loads_strict(handle.read())


# --------------------------------------------------------------------------
# --self-test
# --------------------------------------------------------------------------

def self_check_rank(sigma: int, k: int) -> list[int]:
    """rank[y] = (5*y + 3) % 4**k (a bijection for sigma = 4)."""
    return [(5 * y + 3) % (4 ** k) for y in range(sigma ** k)]


def run_self_test() -> tuple[dict, bool]:
    checks: list[dict] = []

    def record(name, fn):
        try:
            ok, detail = fn()
        except Exception as exc:  # a crash is a failed check, never a pass
            ok, detail = False, f"exception {type(exc).__name__}: {exc}"
        checks.append({"name": name, "pass": bool(ok), "detail": detail})

    # 1. Frozen arithmetic: primary de Bruijn identity, then two independent
    #    secondary paths (direct enumeration and forward-mode evaluation).
    for (sigma, k, w), want, want_total in FROZEN_ARITHMETIC:
        rank = self_check_rank(sigma, k)

        def primary(sigma=sigma, k=k, w=w, rank=rank, want=want, want_total=want_total):
            validate_rank(rank, sigma, k)
            got = charged_minimizer_debruijn(sigma, k, w, rank)
            total = sigma ** (w + k)
            return (got == want and total == want_total,
                    f"charged={got} total={total}; expected {want}/{want_total}")

        def secondary(sigma=sigma, k=k, w=w, rank=rank, want=want):
            brute = charged_minimizer_bruteforce(sigma, k, w, rank)
            picks = minimizer_to_forward_picks(sigma, k, w, rank)
            fwd, violations, _ = charged_forward(sigma, k, w, picks)
            return (brute == want and fwd == want and violations == 0,
                    f"bruteforce={brute} forward={fwd} violations={violations}; "
                    f"expected {want}")

        record(f"arithmetic de Bruijn identity sigma={sigma} k={k} w={w} == {want}",
               primary)
        record(f"arithmetic cross-check bruteforce+forward sigma={sigma} k={k} w={w}",
               secondary)

    # 2. Frozen Kille table.
    for (sigma, k, w), num, den in FROZEN_KILLE:
        def kille(sigma=sigma, k=k, w=w, num=num, den=den):
            got = c_bound(sigma, k, w)
            total = sigma ** (w + k)
            g = g_sigma(sigma, k, w)
            gp = g_prime(sigma, k, w)
            kp = k_prime(k, w)
            ok = (got == num and total == den and g == Fraction(num, den)
                  and gp >= g and kp >= k and kp - k < w and kp % w == 1 % w)
            return ok, (f"C_bound={got}/{total}; expected {num}/{den}; k'={kp}; "
                        f"g'={gp.numerator}/{gp.denominator}")

        record(f"Kille bound sigma={sigma} k={k} w={w} == {num}/{den}", kille)

    # 3. Number-theory sanity for the Kille calculator.
    def number_theory():
        mobius_ok = [_mobius(n) for n in range(1, 11)] == [1, -1, -1, 0, -1, 1, -1, 0, 0, 1]
        l2_ok = [lyndon_count(2, d) for d in range(1, 11)] == [2, 1, 2, 3, 6, 9, 18, 30, 56, 99]
        l4_ok = [lyndon_count(4, d) for d in range(1, 6)] == [4, 6, 20, 60, 204]
        identity_ok = all(
            sum(d * lyndon_count(s, d) for d in _divisors(n)) == s ** n
            for s in range(2, 6) for n in range(1, 13)
        )
        kp_ok = ([k_prime(2, 2), k_prime(1, 5), k_prime(2, 5), k_prime(7, 3), k_prime(8, 3)]
                 == [3, 1, 6, 7, 10])
        ok = mobius_ok and l2_ok and l4_ok and identity_ok and kp_ok
        return ok, (f"mobius={mobius_ok} L2={l2_ok} L4={l4_ok} "
                    f"sum d*L(d)=sigma^n: {identity_ok} k'={kp_ok}")

    record("Kille calculator number theory (mu, Lyndon counts, k')", number_theory)

    # 4. Tampered rank arrays must be rejected.
    base = self_check_rank(4, 3)
    n = len(base)

    def accept_base():
        return validate_rank(base, 4, 3) == n, f"untampered rank accepted (size {n})"

    record("accept untampered rank (sigma=4, k=3)", accept_base)

    tampered: list[tuple[str, object]] = []
    t = list(base); t[1] = t[0]; tampered.append(("duplicate", t))
    t = list(base); t[0] = n; tampered.append(("out-of-range high", t))
    t = list(base); t[0] = -1; tampered.append(("out-of-range negative", t))
    tampered.append(("wrong length short", base[:-1]))
    tampered.append(("wrong length long", base + [n]))
    tampered.append(("wrong length empty", []))
    t = list(base); t[t.index(0)] = False; tampered.append(("boolean False for 0", t))
    t = list(base); t[t.index(1)] = True; tampered.append(("boolean True for 1", t))
    t = list(base); t[0] = float(t[0]); tampered.append(("float", t))
    t = list(base); t[0] = str(t[0]); tampered.append(("string", t))
    t = list(base); t[0] = None; tampered.append(("null", t))
    tampered.append(("not an array", {str(i): v for i, v in enumerate(base)}))

    for label, bad in tampered:
        def reject(bad=bad):
            try:
                validate_rank(bad, 4, 3)
            except SpecError as exc:
                message = str(exc)
            else:
                return False, "validate_rank accepted a tampered rank array"
            res, _, code = verify_obj({"sigma": 4, "k": 3, "w": 2, "rank": bad})
            return (not res["valid"] and code == 1), f"rejected: {message}"

        record(f"reject tampered rank ({label})", reject)

    # 5. Random cross-checks: de Bruijn DP vs direct enumeration vs forward mode,
    #    plus the proven lower bound g'.
    rng = random.Random(20261128)
    configs = ((2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 4),
               (2, 4, 3), (3, 1, 2), (3, 2, 2), (3, 2, 3), (3, 3, 2), (4, 1, 3),
               (4, 2, 2), (4, 3, 3))
    for sigma, k, w in configs:
        size = sigma ** k
        perms = [list(range(size)), list(range(size - 1, -1, -1))]
        for _ in range(3):
            p = list(range(size))
            rng.shuffle(p)
            perms.append(p)

        def cross(sigma=sigma, k=k, w=w, perms=perms):
            total = sigma ** (w + k)
            gp = g_prime(sigma, k, w)
            ok = True
            parts = []
            for rank in perms:
                validate_rank(rank, sigma, k)
                a = charged_minimizer_debruijn(sigma, k, w, rank)
                b = charged_minimizer_bruteforce(sigma, k, w, rank)
                c, viol, _ = charged_forward(
                    sigma, k, w, minimizer_to_forward_picks(sigma, k, w, rank))
                bound_ok = a * gp.denominator >= gp.numerator * total
                if not (a == b == c and viol == 0 and bound_ok):
                    ok = False
                parts.append(f"{a}/{b}/{c}")
            return ok, (f"debruijn/brute/forward: {', '.join(parts)}; "
                        f"total={total}; g'={gp.numerator}/{gp.denominator}")

        record(f"cross-check minimizer sigma={sigma} k={k} w={w}", cross)

    # 6. Forward block evaluation vs direct per-context evaluation (random picks,
    #    forward or not).
    for sigma, k, w in ((2, 2, 3), (3, 1, 3), (4, 2, 2), (2, 3, 4), (3, 2, 3)):
        picks = [rng.randrange(w) for _ in range(sigma ** (w + k - 1))]

        def fwd_cross(sigma=sigma, k=k, w=w, picks=picks):
            validate_forward_picks(picks, sigma, k, w)
            fast, fast_viol, _ = charged_forward(sigma, k, w, picks)
            slow, slow_viol = charged_forward_bruteforce(sigma, k, w, picks)
            return (fast == slow and fast_viol == slow_viol,
                    f"block={fast}/{fast_viol} direct={slow}/{slow_viol}")

        record(f"cross-check forward evaluation sigma={sigma} k={k} w={w}", fwd_cross)

    # 7. End-to-end --verify contract.
    rank432 = self_check_rank(4, 3)
    rank443 = self_check_rank(4, 4)
    picks432 = minimizer_to_forward_picks(4, 3, 2, rank432)
    picks443 = minimizer_to_forward_picks(4, 4, 3, rank443)
    non_forward = [2] * 8
    non_forward[0] = 0  # W0 = 4 (pick 2) -> W1 = 0 (pick 0): 0 + 1 < 2
    m432 = {"sigma": 4, "k": 3, "w": 2, "rank": rank432}
    e2e_cases = (
        ("minimizer correct claim", {**m432, "claimed_charged": 706}, True, 0, 706),
        ("minimizer without claim", dict(m432), True, 0, 706),
        ("minimizer null claim", {**m432, "claimed_charged": None}, True, 0, 706),
        ("minimizer wrong claim", {**m432, "claimed_charged": 705}, True, 1, 706),
        ("minimizer explicit mode", {**m432, "mode": "minimizer"}, True, 0, 706),
        ("minimizer k=4 w=3 claim",
         {"sigma": 4, "k": 4, "w": 3, "rank": rank443, "claimed_charged": 8673},
         True, 0, 8673),
        ("forward correct claim",
         {"sigma": 4, "k": 3, "w": 2, "forward_picks": picks432, "claimed_charged": 706},
         True, 0, 706),
        ("forward k=4 w=3 claim",
         {"sigma": 4, "k": 4, "w": 3, "forward_picks": picks443, "claimed_charged": 8673},
         True, 0, 8673),
        ("forward non-monotone scheme",
         {"sigma": 2, "k": 1, "w": 3, "forward_picks": non_forward}, False, 1, None),
        ("forward pick out of range",
         {"sigma": 2, "k": 1, "w": 2, "forward_picks": [0, 1, 2, 0]}, False, 1, None),
        ("forward boolean pick",
         {"sigma": 2, "k": 1, "w": 2, "forward_picks": [0, True, 0, 1]}, False, 1, None),
        ("forward wrong length",
         {"sigma": 2, "k": 1, "w": 2, "forward_picks": [0, 1, 0]}, False, 1, None),
        ("both payload keys", {**m432, "forward_picks": picks432}, False, 1, None),
        ("no payload key", {"sigma": 4, "k": 3, "w": 2}, False, 1, None),
        ("unknown key", {**m432, "claimed": 706}, False, 1, None),
        ("mode mismatch", {**m432, "mode": "forward"}, False, 1, None),
        ("boolean sigma", {**m432, "sigma": True}, False, 1, None),
        ("float k", {**m432, "k": 3.0}, False, 1, None),
        ("w below 2", {**m432, "w": 1}, False, 1, None),
        ("sigma below 2", {"sigma": 1, "k": 1, "w": 2, "rank": [0]}, False, 1, None),
        ("missing w", {"sigma": 4, "k": 3, "rank": rank432}, False, 1, None),
        ("boolean claimed_charged", {**m432, "claimed_charged": True}, False, 1, None),
        ("negative claimed_charged", {**m432, "claimed_charged": -1}, False, 1, None),
        ("top-level array", [4, 3, 2], False, 1, None),
    )
    for label, obj, want_valid, want_code, want_charged in e2e_cases:
        def e2e(obj=obj, want_valid=want_valid, want_code=want_code,
                want_charged=want_charged):
            res, errs, code = verify_obj(obj)
            ok = (tuple(res) == RESULT_KEYS and res["valid"] is want_valid
                  and code == want_code
                  and (want_charged is None or res["charged"] == want_charged))
            if want_valid and ok:
                ok = (res["total"] == res["sigma"] ** (res["w"] + res["k"])
                      and res["c_bound"] == c_bound(res["sigma"], res["k"], res["w"])
                      and isinstance(res["g_prime_num"], int)
                      and isinstance(res["g_prime_den"], int))
            return ok, (f"valid={res['valid']} exit={code} charged={res['charged']} "
                        f"claimed_matches={res['claimed_matches']} errors={errs}")

        record(f"verify contract: {label}", e2e)

    # 8. Strict JSON parsing.
    def strict_json():
        rejected = []
        for text in ('{"sigma": 4, "sigma": 4}', '{"sigma": NaN}',
                     '{"sigma": Infinity}', '{"sigma": -Infinity}'):
            try:
                _loads_strict(text)
            except ValueError:
                rejected.append(True)
            else:
                rejected.append(False)
        good = _loads_strict('{"sigma": 4, "k": 3, "w": 2}') == {"sigma": 4, "k": 3, "w": 2}
        return all(rejected) and good, f"rejected={rejected} plain_object_ok={good}"

    record("strict JSON (duplicate keys, NaN, Infinity)", strict_json)

    passed = sum(1 for c in checks if c["pass"])
    failed = len(checks) - passed
    summary = {
        "self_test": "pass" if failed == 0 else "fail",
        "passed": passed,
        "failed": failed,
        "checks": checks,
    }
    return summary, failed == 0


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)  # exact big totals must serialize
    parser = argparse.ArgumentParser(
        prog="verifier_v2.py",
        description="Blind Verifier V2 for C1': exact minimizer density "
                    "(de Bruijn identity) and the Kille et al. lower bound.",
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true",
                       help="run built-in checks; exit 0 iff all pass")
    group.add_argument("--verify", metavar="JSON_FILE",
                       help="verify a minimizer order or forward scheme")
    args = parser.parse_args(argv)

    if args.self_test:
        summary, ok = run_self_test()
        print(json.dumps(summary, indent=2))
        return 0 if ok else 1

    try:
        obj = load_json_file(args.verify)
    except (OSError, ValueError, RecursionError) as exc:
        print(json.dumps(_empty_result()))
        print(f"verifier_v2: cannot load {args.verify}: {exc}", file=sys.stderr)
        return 1

    res, errors, code = verify_obj(obj)
    print(json.dumps(res))
    for message in errors:
        print(f"verifier_v2: {message}", file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())

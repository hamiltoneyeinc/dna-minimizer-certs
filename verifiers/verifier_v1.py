"""Verify minimizer and forward-scheme certificates by exact enumeration."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def _int_array(
    values: object, sigma: int, digits: int, field: str, *, upper: int | None = None
) -> list[int]:
    # The bit-length check rejects impossible lengths before exponentiation.
    if (
        type(values) is not list
        or digits >= len(values).bit_length()
        or len(values) != sigma**digits
    ):
        raise ValueError(f"{field} must be a list of length sigma**{digits}")
    limit = len(values) if upper is None else upper
    if any(type(value) is not int or not 0 <= value < limit for value in values):
        raise ValueError(f"{field} entries must be integers in [0, {limit})")
    return values


def minimizer_picks(sigma: int, w: int, rank: list[int]) -> list[int]:
    size = len(rank)
    earlier_positions = range(w - 2, -1, -1)
    picks = []
    for window in range(size * sigma ** (w - 1)):
        best_rank = rank[window % size]
        best_position = w - 1
        # Drop one base at a time from the right. Equal ranks favor the earlier position.
        for position in earlier_positions:
            window //= sigma
            candidate = rank[window % size]
            if candidate <= best_rank:
                best_rank = candidate
                best_position = position
        picks.append(best_position)
    return picks


def count_charged(sigma: int, picks: list[int]) -> int:
    window_count = len(picks)
    charged = 0
    for context in range(sigma * window_count):
        # Divide off the last base for W0 and reduce away the first base for W1.
        left = picks[context // sigma]
        right = picks[context % window_count] + 1
        if right < left:
            raise ValueError(f"forward_picks move backward at context {context}")
        charged += left != right
    return charged


def kille_count(sigma: int, k: int, w: int) -> int:
    length = w + k
    primitive_words = {}
    charged = 0
    for period in range(1, length + 1):
        if length % period:
            continue
        # Remove words obtained by repeating a shorter primitive word.
        primitive = sigma**period - sum(
            count for shorter, count in primitive_words.items() if period % shorter == 0
        )
        primitive_words[period] = primitive
        # Every primitive rotation class has exactly period representatives.
        charged += (primitive // period) * ((period + w - 1) // w)
    return charged


def kille_bound(sigma: int, k: int, w: int) -> tuple[int, Fraction]:
    count = kille_count(sigma, k, w)
    density = Fraction(count, sigma ** (w + k))
    k_prime = k + (1 - k) % w
    if k_prime != k:
        adjusted = Fraction(kille_count(sigma, k_prime, w), sigma ** (w + k_prime))
        density = max(density, adjusted)
    return count, density


_UNVERIFIED = dict.fromkeys(
    (
        "mode", "sigma", "k", "w", "charged", "total", "c_bound",
        "claimed_matches", "g_prime_num", "g_prime_den",
    )
) | {"valid": False, "matches_bound": False}


def verify(certificate: object) -> dict[str, object]:
    result = _UNVERIFIED.copy()
    try:
        if not isinstance(certificate, dict):
            raise ValueError("certificate must be a JSON object")
        has_rank = "rank" in certificate
        has_picks = "forward_picks" in certificate
        if has_rank == has_picks:
            raise ValueError("certificate must contain exactly one of rank and forward_picks")
        result["mode"] = "minimizer" if has_rank else "forward"

        sigma, k, w = (certificate.get(field) for field in ("sigma", "k", "w"))
        for field, value, minimum in (("sigma", sigma, 2), ("k", k, 1), ("w", w, 2)):
            if type(value) is not int or value < minimum:
                raise ValueError(f"{field} must be an integer >= {minimum}")
            result[field] = value

        claim = certificate.get("claimed_charged")
        if claim is not None and type(claim) is not int:
            raise ValueError("claimed_charged must be an integer or null")

        if has_rank:
            rank = _int_array(certificate["rank"], sigma, k, "rank")
            if len(set(rank)) != len(rank):
                raise ValueError("rank must be a permutation")
            picks = minimizer_picks(sigma, w, rank)
        else:
            picks = _int_array(
                certificate["forward_picks"], sigma, w + k - 1, "forward_picks", upper=w
            )

        charged = count_charged(sigma, picks)
        c_bound, g_prime = kille_bound(sigma, k, w)
        result.update(
            valid=True,
            charged=charged,
            total=sigma * len(picks),
            c_bound=c_bound,
            matches_bound=charged == c_bound,
            claimed_matches=None if claim is None else charged == claim,
            g_prime_num=g_prime.numerator,
            g_prime_den=g_prime.denominator,
        )
    except ValueError as error:
        result["error"] = str(error)
    return result


def self_test() -> bool:
    checks = {}
    for k, w, expected in ((3, 2, 706), (4, 3, 8673)):
        size = 4**k
        rank = [(5 * index + 3) % size for index in range(size)]
        result = verify({"sigma": 4, "k": k, "w": w, "rank": rank})
        checks[f"affine_4_{k}_{w}"] = (result["charged"], result["total"]) == (
            expected, 4 ** (w + k)
        )

    for sigma, k, w, expected, total in (
        (2, 5, 2, 74, 128),
        (4, 3, 2, 616, 1024),
        (4, 4, 3, 7024, 16384),
        (4, 5, 2, 9364, 16384),
        (4, 5, 4, 87384, 262144),
        (4, 6, 5, 1143904, 4194304),
    ):
        checks[f"kille_{sigma}_{k}_{w}"] = (
            sigma ** (w + k) == total
            and kille_bound(sigma, k, w) == (expected, Fraction(expected, total))
        )
    checks["kille_adjusted_k"] = kille_bound(2, 2, 2) == (9, Fraction(5, 8))

    # Shur, arXiv:2506.05277v1, Appendix C. Complete the UHS order by k-mer index.
    order = [
        0b01010, 0b01000, 0b00010, 0b10010, 0b01011, 0b11010, 0b01001, 0b01100,
        0b01110, 0b11011, 0b00011, 0b00110, 0b01111, 0b10011, 0b00000, 0b11000,
        0b11110, 0b11111,
    ]
    order.extend(sorted(set(range(32)).difference(order)))
    rank = [0] * 32
    for priority, index in enumerate(order):
        rank[index] = priority
    result = verify({"sigma": 2, "k": 5, "w": 2, "rank": rank})
    checks["shur_2_5_2"] = (result["charged"], result["total"], result["matches_bound"]) == (
        74, 128, True
    )

    for name, rank in (
        ("duplicate", [0, 0]),
        ("out_of_range", [0, 2]),
        ("wrong_length", [0]),
        ("boolean", [0, True]),
    ):
        result = verify({"sigma": 2, "k": 1, "w": 2, "rank": rank})
        checks[f"reject_rank_{name}"] = not result["valid"]

    result = verify({"sigma": 2, "k": 1, "w": 2, "forward_picks": [0, 0, 1, 0]})
    checks["forward_charged"] = (result["charged"], result["total"]) == (6, 8)
    result = verify({"sigma": 2, "k": 1, "w": 3, "forward_picks": [0, 2, 0, 0, 0, 0, 0, 0]})
    checks["reject_backward_pick"] = not result["valid"]

    passed = all(checks.values())
    print(json.dumps({"passed": passed, "checks": checks}))
    return passed


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--self-test", action="store_true")
    modes.add_argument("--verify", type=Path, metavar="JSON_FILE")
    args = parser.parse_args()

    if args.self_test:
        return 0 if self_test() else 1
    try:
        result = verify(json.loads(args.verify.read_text(encoding="utf-8")))
    except (OSError, ValueError, RecursionError) as error:
        result = _UNVERIFIED | {"error": str(error)}
    print(json.dumps(result))
    return 0 if result["valid"] and result["claimed_matches"] is not False else 1


if __name__ == "__main__":
    raise SystemExit(main())

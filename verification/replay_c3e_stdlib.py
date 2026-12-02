#!/usr/bin/env python3
"""Independent referee replay of a C_3e masked-simplex certificate.

Standard library only (json, fractions, decimal). Every real quantity is an
outward-rounded Decimal interval built from +, -, *, / under ROUND_FLOOR /
ROUND_CEILING contexts. Logarithms and pi come from series with explicit
remainder bounds written here; decimal's own ln/exp are used only as a
cross-check, never in the certified chain.

Theorem replayed (all of it re-derived from 3e.md, nothing imported):
  M subset Z finite, w: M -> Z_{>=0}, N >= 1, labels d with witnesses
  (a_d, b_d) in M^2, a_d - b_d = d, counts n_d >= 0, sum n_d = N, d distinct.
  L := max(sum n_d w(a_d), sum n_d w(b_d)),  V_N := {x in M^N : sum w(x_i) <= L}.
  Q := 2(max M - min M) + 1 and phi(x) := sum x_i Q^i.  phi is injective on
  (M+M)^N and on (M-M)^N, so A_N := phi(V_N) has |A_N +- A_N| = |V_N +- V_N|.
  (i)  |V_N - V_N| >= N! / prod n_d!   (label-assignment words x, y with x-y
       the label vector, both of weight <= L)
  (ii) |V_N + V_N| <= y^{-2L} Z(y)^N,  Z(y) = sum_{s in M+M} y^{w+(s)},
       w+(s) = min_{a+b=s} w(a)+w(b), any 0 < y < 1 (Chernoff).
  => C_3e >= log|A_N - A_N| / log|A_N + A_N| >= LB_D / UB_S.
"""
import json
import random
import sys
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN, Inexact, Rounded, setcontext
from fractions import Fraction

setcontext(Context(prec=2000, traps=[Inexact, Rounded]))

PREC = 70
F = Context(prec=PREC, rounding=ROUND_FLOOR, Emax=10**8, Emin=-10**8)
C = Context(prec=PREC, rounding=ROUND_CEILING, Emax=10**8, Emin=-10**8)
H = Context(prec=PREC + 20, rounding=ROUND_HALF_EVEN, Emax=10**8, Emin=-10**8)

RECORD_FINITE = Decimal("1.2725580202099648009")
RECORD_LIMIT = Decimal("1.2725580202135")


class CertError(Exception):
    pass


def iv(x):
    if isinstance(x, tuple):
        return x
    if isinstance(x, Fraction):
        n, d = Decimal(x.numerator), Decimal(x.denominator)
        return (F.divide(n, d), C.divide(n, d))
    d = Decimal(x)
    return (F.plus(d), C.plus(d))


def add(x, y):
    x, y = iv(x), iv(y)
    return (F.add(x[0], y[0]), C.add(x[1], y[1]))


def sub(x, y):
    x, y = iv(x), iv(y)
    return (F.subtract(x[0], y[1]), C.subtract(x[1], y[0]))


def mul(x, y):
    x, y = iv(x), iv(y)
    lo = min(F.multiply(a, b) for a in x for b in y)
    hi = max(C.multiply(a, b) for a in x for b in y)
    return (lo, hi)


def div(x, y):
    x, y = iv(x), iv(y)
    if y[0] <= 0 <= y[1]:
        raise ZeroDivisionError("interval divisor contains 0")
    lo = min(F.divide(a, b) for a in x for b in y)
    hi = max(C.divide(a, b) for a in x for b in y)
    return (lo, hi)


def neg(x):
    x = iv(x)
    return (x[1].copy_negate(), x[0].copy_negate())


def atanh_frac(z):
    """Interval for atanh(z), z an exact Fraction with |z| <= 1/2."""
    assert abs(z) <= Fraction(1, 2)
    zi = iv(z)
    z2 = mul(zi, zi)
    term = zi
    acc = (Decimal(0), Decimal(0))
    j = 0
    absz = abs(z)
    while True:
        acc = add(acc, div(term, 2 * j + 1))
        term = mul(term, z2)
        j += 1
        bound_frac = absz ** (2 * j + 1) / ((2 * j + 1) * (1 - absz * absz))
        if bound_frac < Fraction(1, 10 ** (PREC + 5)):
            b = iv(bound_frac)[1]
            return (F.subtract(acc[0], b), C.add(acc[1], b))


LN2 = mul(2, atanh_frac(Fraction(1, 3)))


def ln_frac(x):
    """Rigorous interval for ln(x), x an exact positive Fraction."""
    if x <= 0:
        raise ValueError("ln of non-positive")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / (Fraction(2) ** k) if k >= 0 else x * (Fraction(2) ** (-k))
    while m > Fraction(4, 3):
        m /= 2
        k += 1
    while m < Fraction(2, 3):
        m *= 2
        k -= 1
    z = (m - 1) / (m + 1)
    return add(mul(k, LN2), mul(2, atanh_frac(z)))


def ln_iv(x):
    """ln over a positive interval with Decimal endpoints (monotone)."""
    lo = ln_frac(Fraction(x[0]))[0]
    hi = ln_frac(Fraction(x[1]))[1]
    return (lo, hi)


def atan_inv(n):
    """Interval for atan(1/n), integer n >= 2 (alternating series)."""
    x = Fraction(1, n)
    acc = (Decimal(0), Decimal(0))
    j = 0
    while True:
        t = x ** (2 * j + 1) / (2 * j + 1)
        acc = add(acc, iv(t) if j % 2 == 0 else neg(iv(t)))
        j += 1
        nxt = x ** (2 * j + 1) / (2 * j + 1)
        if nxt < Fraction(1, 10 ** (PREC + 5)):
            b = iv(nxt)[1]
            return (F.subtract(acc[0], b), C.add(acc[1], b))


PI = sub(mul(16, atan_inv(5)), mul(4, atan_inv(239)))
LN_2PI = add(LN2, ln_iv(PI))


def ln_factorial(n):
    """Rigorous interval for ln(n!) (exact for n <= 60, Robbins otherwise)."""
    if n < 0:
        raise ValueError
    if n <= 1:
        return (Decimal(0), Decimal(0))
    if n <= 60:
        f = 1
        for k in range(2, n + 1):
            f *= k
        return ln_frac(Fraction(f))
    lnn = ln_frac(Fraction(n))
    main = add(sub(mul(n, lnn), n), mul(Fraction(1, 2), add(LN_2PI, lnn)))
    return (F.add(main[0], iv(Fraction(1, 12 * n + 1))[0]),
            C.add(main[1], iv(Fraction(1, 12 * n))[1]))


def pos_pow(x, e):
    """x^e for a positive interval x and integer e >= 0 (square and multiply)."""
    r = (Decimal(1), Decimal(1))
    b = x
    while e:
        if e & 1:
            r = (F.multiply(r[0], b[0]), C.multiply(r[1], b[1]))
        e >>= 1
        if e:
            b = (F.multiply(b[0], b[0]), C.multiply(b[1], b[1]))
    return r


def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def parse_and_check(cert):
    if cert.get("target") != "C_3e" or cert.get("mode") != "masked_simplex":
        raise CertError("not a C_3e masked_simplex certificate")
    M, w, N = cert["M"], cert["w"], cert["N"]
    if not isinstance(M, list) or not M or not all(is_int(a) for a in M):
        raise CertError("M must be a non-empty list of integers (1-D alphabet)")
    if len(set(M)) != len(M):
        raise CertError("M has repeated elements")
    if not isinstance(w, list) or len(w) != len(M) or not all(is_int(v) for v in w):
        raise CertError("w must be an integer list aligned with M")
    if any(v < 0 for v in w):
        raise CertError("negative weight")
    if not is_int(N) or N < 1:
        raise CertError("N must be a positive integer")
    ystr = cert["y"]
    if not isinstance(ystr, str):
        raise CertError("y must be a 'p/q' string")
    y = Fraction(ystr)
    if not (0 < y < 1):
        raise CertError("y must lie in (0,1)")
    wmap = dict(zip(M, w))
    terms = cert["diff_terms"]
    seen = set()
    total = 0
    La = Lb = 0
    counts = []
    for t in terms:
        d, a, b, n = t["d"], t["a"], t["b"], t["count"]
        if not all(is_int(v) for v in (d, a, b, n)):
            raise CertError("non-integer field in diff_terms")
        if a not in wmap or b not in wmap:
            raise CertError(f"witness digit outside M for d={d}")
        if a - b != d:
            raise CertError(f"bad witness: {a}-{b} != {d}")
        if d in seen:
            raise CertError(f"duplicate label d={d}")
        seen.add(d)
        if n < 0:
            raise CertError("negative count")
        total += n
        La += n * wmap[a]
        Lb += n * wmap[b]
        counts.append(n)
    if total != N:
        raise CertError(f"sum of counts {total} != N {N}")
    return M, w, N, y, counts, La, Lb


def sum_weights(M, w, skip_pair=None):
    lo, hi = min(M), max(M)
    INF = 1 << 62
    best = [INF] * (2 * (hi - lo) + 1)
    pairs = sorted(zip(M, w))
    for i in range(len(pairs)):
        a, wa = pairs[i]
        base = a - 2 * lo
        for b, wb in pairs[i:]:
            if skip_pair is not None and (a, b) == skip_pair:
                continue
            s = base + b
            v = wa + wb
            if v < best[s]:
                best[s] = v
    return {s + 2 * lo: v for s, v in enumerate(best) if v < INF}


def certify(cert, skip_pair=None, spot_checks=400, verbose=True):
    M, w, N, y, counts, La, Lb = parse_and_check(cert)
    L = max(La, Lb)
    Q = 2 * (max(M) - min(M)) + 1
    wplus = sum_weights(M, w, skip_pair=skip_pair)
    if spot_checks and skip_pair is None:
        rng = random.Random(20261202)
        wmap = dict(zip(M, w))
        keys = list(wplus)
        for s in rng.sample(keys, min(spot_checks, len(keys))) + [min(keys), max(keys)]:
            m = min(wmap[a] + wmap[s - a] for a in M if (s - a) in wmap)
            if m != wplus[s]:
                raise CertError(f"w+ table self-check failed at s={s}")
    hist = {}
    for v in wplus.values():
        hist[v] = hist.get(v, 0) + 1
    yi = iv(y)
    Z = (Decimal(0), Decimal(0))
    prev_v, prev_p = 0, (Decimal(1), Decimal(1))
    for v in sorted(hist):
        p = pos_pow(yi, v - prev_v)
        p = (F.multiply(prev_p[0], p[0]), C.multiply(prev_p[1], p[1]))
        prev_v, prev_p = v, p
        Z = add(Z, mul(hist[v], p))
    lnZ = ln_iv(Z)
    lny = ln_frac(y)
    log_S_ub = add(mul(2 * L, neg(lny)), mul(N, lnZ))
    lnNf = ln_factorial(N)
    cache = {}
    acc = (Decimal(0), Decimal(0))
    for n in counts:
        if n not in cache:
            cache[n] = ln_factorial(n)
        acc = add(acc, cache[n])
    log_D_lb = sub(lnNf, acc)
    if log_D_lb[0] <= 0 or log_S_ub[0] <= 0:
        raise CertError("degenerate logs")
    ratio = (F.divide(log_D_lb[0], log_S_ub[1]), C.divide(log_D_lb[1], log_S_ub[0]))
    out = {
        "valid": True,
        "M_size": len(M),
        "M_min": min(M),
        "M_max": max(M),
        "Q_carry_free_base": Q,
        "sumset_size_M_plus_M": len(wplus),
        "N": N,
        "L_a": La,
        "L_b": Lb,
        "L": L,
        "La_equals_Lb": La == Lb,
        "Z_y": [str(H.plus(Z[0])), str(H.plus(Z[1]))],
        "log_D_lb": str(H.plus(log_D_lb[0])),
        "log_S_ub": str(H.plus(log_S_ub[1])),
        "certified_lower_bound_floor": str(Context(prec=30, rounding=ROUND_FLOOR).plus(ratio[0])),
        "enclosure_width_of_LB_D_over_UB_S": str(Context(prec=5).subtract(ratio[1], ratio[0])),
        "beats_finite_record": ratio[0] > RECORD_FINITE,
        "beats_limit_threshold": ratio[0] > RECORD_LIMIT,
        "margin_over_limit_threshold": str(Context(prec=12, rounding=ROUND_FLOOR).subtract(ratio[0], RECORD_LIMIT)),
    }
    if verbose:
        print(json.dumps(out, indent=2))
    return out


def self_tests():
    lnten = ln_frac(Fraction(10))
    ref = H.ln(Decimal(10))
    assert lnten[0] <= ref <= lnten[1], "ln(10) enclosure fails vs decimal.ln"
    pi_lo = Decimal("3.14159265358979323846264338327950288419716939937510")
    pi_hi = Decimal("3.14159265358979323846264338327950288419716939937511")
    assert PI[0] <= pi_hi and pi_lo <= PI[1] and C.subtract(PI[1], PI[0]) < Decimal("1e-60")
    for n in (61, 100, 1000):
        exact = 1
        for k in range(2, n + 1):
            exact *= k
        e = ln_frac(Fraction(exact))
        r = ln_factorial(n)
        assert r[0] <= e[1] and e[0] <= r[1], f"Robbins enclosure misses exact ln({n}!)"
    return {"ln10_width": str(Context(prec=3).subtract(lnten[1], lnten[0])),
            "pi_width": str(Context(prec=3).subtract(PI[1], PI[0]))}


if __name__ == "__main__":
    from pathlib import Path
    default_cert = Path(__file__).resolve().parents[1] / "certificate" / "cert_C3e.json"
    path = sys.argv[1] if len(sys.argv) > 1 else str(default_cert)
    print("self_tests", self_tests())
    with open(path) as fh:
        cert = json.load(fh)
    try:
        certify(cert)
    except CertError as e:
        print(json.dumps({"valid": False, "reason": str(e)}))
        sys.exit(1)

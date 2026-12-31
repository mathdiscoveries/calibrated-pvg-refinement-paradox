#!/usr/bin/env python3
"""Check rational games, enclose constants and sample sharpness families.

For Theorems 9, 10, 15, 16 and 19, compute accuracies with fractions.
For the log-loss comparisons, bound the series remainder with rationals
and check the strict order independently with rational power products.
Bound the sharp constants by squaring rational endpoints after rescaling.
The perturbation and profile samples use floating point. In particular,
the proof of Theorem 12 derives the coarse accuracy algebraically.
Values are emitted through `ouropen_emit.Emitter`.
"""
# Standard Library
import math
from fractions import Fraction
from fractions import Fraction as F

# First Party
from ouropen_emit import Emitter

ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


def frac_tex(x):
    """LaTeX form of an exact rational (signed `\\tfrac` or integer)."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    sign = '-' if x < 0 else ''
    return f'{sign}\\tfrac{{{abs(x.numerator)}}}{{{x.denominator}}}'


def vec_tex(v):
    """LaTeX form of a vector of exact rationals."""
    return '(' + ',\\,'.join(frac_tex(x) for x in v) + ')'


def push(pi, p, k):
    """Pushforward of the law `p` along the signal map `pi` into `k` atoms."""
    out = [ZERO] * k
    for j, pj in enumerate(p):
        out[pi[j]] += pj
    return out


def mix(rows, h):
    """Mixture of the rows with weights `h`."""
    return [sum(hc * r[j] for hc, r in zip(h, rows)) for j in range(len(rows[0]))]


def report(p, q, null=ONE):
    """Calibrated acceptance report p/(p+q); `null` on common nulls."""
    return [a / (a + b) if a + b > 0 else null for a, b in zip(p, q)]


def bayes_acc(p, q):
    return sum(max(a, b) for a, b in zip(p, q)) / 2


def brier(p, q):
    return sum(a * b / (a + b) for a, b in zip(p, q) if a + b > 0) / 2


def helpful(p, q):
    return sum(a * a / (a + b) for a, b in zip(p, q) if a + b > 0)


def sneaky(p, q):
    return sum(b * a / (a + b) for a, b in zip(p, q) if a + b > 0)


LOG_TERMS = 160


def log_enclosure(x):
    """Exact rational [lo, hi] containing log(x) for rational x in (0, 1].

    With z = (x - 1)/(x + 1), log(x) = 2 sum_{i>=0} z^(2i+1)/(2i+1).  The
    tail after n = LOG_TERMS terms is at most
    2 |z|^(2n+1) / ((2n+1)(1 - z^2)) in absolute value.
    """
    x = Fraction(x)
    if not 0 < x <= 1:
        raise ValueError(f'log_enclosure needs 0 < x <= 1, got {x}')
    z = (x - 1) / (x + 1)
    z2 = z * z
    tot, power = ZERO, z
    for i in range(LOG_TERMS):
        tot += power / (2 * i + 1)
        power *= z2
    rem = 2 * abs(power) / ((2 * LOG_TERMS + 1) * (1 - z2))
    return 2 * tot - rem, 2 * tot + rem


def logloss(p, q):
    """Exact rational [lo, hi] for the binary log loss in nats.

    Equal priors; messages with zero mass contribute 0 log 0 = 0.
    """
    lo = hi = ZERO
    for a, b in zip(p, q):
        for c in (a, b):
            if c > 0:
                log_lo, log_hi = log_enclosure(Fraction(c) / (a + b))
                lo -= c * log_hi / 2
                hi -= c * log_lo / 2
    return lo, hi


def log_power_product(p, q, n):
    """prod (p/(p+q))^(n p) (q/(p+q))^(n q); log loss = -log(prod)/(2n)."""
    out = ONE
    for a, b in zip(p, q):
        for c in (a, b):
            if c > 0:
                e = n * c
                assert e.denominator == 1
                out *= (c / (a + b))**e.numerator
    return out


def lcm_den(*vecs):
    n = 1
    for v in vecs:
        for x in v:
            n = n * Fraction(x).denominator // math.gcd(n, Fraction(x).denominator)
    return n


def gain(d, v):
    return sum(a * b for a, b in zip(d, v))


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def metrics(p, q):
    return {
        'acc': bayes_acc(p, q),
        'brier': brier(p, q),
        'help': helpful(p, q),
        'sneak': sneaky(p, q),
        'log': logloss(p, q),
    }


def check_identities(e, tag, p, q):
    e.check(f'{tag}_brier_half_sneaky', brier(p, q) == sneaky(p, q) / 2)
    e.check(f'{tag}_help_plus_sneak', helpful(p, q) + sneaky(p, q) == 1)


def emit_decimal(e, key, x, places):
    """Print the rational `x`, which must have at most `places` decimals."""
    fmt = f'.{places}f'
    e.check(f'{key}_printed_exact', Fraction(format(float(x), fmt)) == x)
    e.emit(key, float(x), fmt=fmt)


def emit_metric_pair(e, tag, mc, mf):
    for name in ('acc', 'brier', 'help', 'sneak'):
        for side, m in (('c', mc), ('f', mf)):
            e.emit(f'{tag}_{name}_{side}', m[name], tex=frac_tex(m[name]))
    # outward six-decimal bounds: coarse rounded up, fine rounded down
    scale = 10**6
    hi_c, lo_f = mc['log'][1], mf['log'][0]
    log_c_hi = Fraction(math.ceil(hi_c * scale), scale)
    log_f_lo = Fraction(math.floor(lo_f * scale), scale)
    e.check(f'{tag}_log_outward', hi_c <= log_c_hi < log_f_lo <= lo_f)
    emit_decimal(e, f'{tag}_log_c', log_c_hi, 6)
    emit_decimal(e, f'{tag}_log_f', log_f_lo, 6)


def strictly_worse(e, tag, pc, qc, pf, qf):
    """Every metric strictly worse in fine play, log loss by exact powers."""
    mc, mf = metrics(pc, qc), metrics(pf, qf)
    e.check(f'{tag}_acc_drop', mf['acc'] < mc['acc'])
    e.check(f'{tag}_brier_rise', mf['brier'] > mc['brier'])
    e.check(f'{tag}_help_drop', mf['help'] < mc['help'])
    e.check(f'{tag}_sneak_rise', mf['sneak'] > mc['sneak'])
    n = lcm_den(pc, qc, pf, qf)
    e.check(f'{tag}_log_rise_exact',
            log_power_product(pf, qf, n) < log_power_product(pc, qc, n))
    e.check(f'{tag}_log_rise_enclosed', mf['log'][0] > mc['log'][1])
    check_identities(e, tag + '_c', pc, qc)
    check_identities(e, tag + '_f', pf, qf)
    return mc, mf


def elimination_margins(rows, q):
    """Successive-elimination margins for Helpful rows on one Sneaky law.

    When every changing coordinate has positive total mass throughout the
    convex hull of rows i..end, and every coordinate where row i+1 - row i
    is positive (negative) is minimized (maximized) at row i across rows
    i..end, the gain at row i is a lower bound on the gain against every
    calibrated report induced by a mixture of rows i..end. Row i+1 strictly
    beats row i throughout that hull when this lower bound is positive.
    """
    out = []
    for i in range(len(rows) - 1):
        d = sub(rows[i + 1], rows[i])
        rest = rows[i:]
        for j, dj in enumerate(d):
            col = [r[j] for r in rest]
            if dj > 0:
                assert rows[i][j] == min(col)
            if dj < 0:
                assert rows[i][j] == max(col)
        out.append(gain(d, report(rows[i], q)))
    return out


def coarse_binary_unique_first(rows, q):
    """Binary coarse game: rows with first mass below q[0] force v1 < v2."""
    firsts = [r[0] for r in rows]
    ok = all(x < q[0] for x in firsts) and q[1] > 0
    ok = ok and firsts[0] < min(firsts[1:])
    return ok


def fine_equilibrium_exists(e, tag, rows, q):
    """The last row is a best response to its own calibrated report."""
    v = report(rows[-1], q)
    gains = [gain(sub(r, rows[-1]), v) for r in rows[:-1]]
    e.check(f'{tag}_last_row_best', all(g < 0 for g in gains))


def isqrt_frac_bounds(num_sq, scale):
    """Floor and ceiling of sqrt(num_sq) * scale as integers (num_sq int)."""
    s = math.isqrt(num_sq * scale * scale)
    lo = s
    hi = s if s * s == num_sq * scale * scale else s + 1
    return lo, hi


def mul5(x, y):
    """Product of a + b sqrt(5) pairs with rational a, b."""
    return x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def main():
    e = Emitter()
    half = HALF

    # ---- Section 7 witness box (verbatim in the paper) ----
    from fractions import Fraction as F
    q = (F(2, 3), F(1, 3), 0)
    P0, P1 = (0, F(49, 50), F(1, 50)), (F(1, 8), F(1, 3), F(13, 24))
    acc = lambda p, q: sum(map(max, p, q)) / 2
    merge = lambda x: (x[0], x[1] + x[2])
    assert acc(merge(P0), merge(q)) == F(5, 6)
    assert acc(P1, q) == F(37, 48)
    e.check('witness_box', acc(merge(P0), merge(q)) > acc(P1, q))

    # ---- Theorem C5: minimal Helpful paradox, binary -> ternary ----
    pi5 = [0, 1, 1]
    P = [list(map(Fraction, P0)), list(map(Fraction, P1))]
    Q = [list(map(Fraction, q))]
    Pc = [push(pi5, r, 2) for r in P]
    Qc = [push(pi5, r, 2) for r in Q]
    for r in P + Q:
        e.check('c5_prob', sum(r) == 1 and min(r) >= 0)
    d = sub(P[1], P[0])
    dc = sub(Pc[1], Pc[0])
    g_c1 = gain(dc, report(Pc[1], Qc[0]))  # coarse gain at the far end
    g_f0 = gain(d, report(P[0], Q[0]))  # fine gain at the near end
    e.check('c5_coarse_gain_neg', g_c1 < 0)
    e.check('c5_fine_gain_pos', g_f0 > 0)
    e.check('c5_last_mass', min(P[0][2], P[1][2]) > 0 and Q[0][2] == 0)
    e.emit('c5_gain_c', g_c1, tex=frac_tex(g_c1))
    e.emit('c5_gain_f', g_f0, tex=frac_tex(g_f0))
    rep_c = report(Pc[0], Qc[0])
    rep_f = report(P[1], Q[0])
    e.emit_table('c5_rep_c', vec_tex(rep_c))
    e.emit_table('c5_rep_f', vec_tex(rep_f))
    e.emit_table('c5_P0', vec_tex(P[0]))
    e.emit_table('c5_P1', vec_tex(P[1]))
    e.emit_table('c5_Q', vec_tex(Q[0]))
    e.emit_table('c5_Pc1', vec_tex(Pc[1]))
    e.emit_table('c5_Qc', vec_tex(Qc[0]))
    e.check('c5_coarse_exists', gain(dc, report(Pc[0], Qc[0])) < 0)
    e.check('c5_fine_exists', gain(d, report(P[1], Q[0])) > 0)
    mc, mf = strictly_worse(e, 'c5', Pc[0], Qc[0], P[1], Q[0])
    emit_metric_pair(e, 'c5', mc, mf)

    # ---- Theorem C6: minimal Sneaky paradox, ternary -> quaternary ----
    pi6 = [0, 1, 2, 2]
    tw = Fraction(1, 20)
    p6 = [tw * x for x in (10, 1, 8, 1)]
    Q6 = [[tw * x for x in (1, 6, 7, 6)], [tw * x for x in (2, 8, 8, 2)]]
    p6c = push(pi6, p6, 3)
    Q6c = [push(pi6, r, 3) for r in Q6]
    for r in [p6] + Q6:
        e.check('c6_prob', sum(r) == 1 and min(r) >= 0)
    d6 = sub(Q6[1], Q6[0])
    d6c = sub(Q6c[1], Q6c[0])
    s_c0 = gain(d6c, report(p6c, Q6c[0]))  # coarse Sneaky gain at Q0
    s_f1 = gain(d6, report(p6, Q6[1]))  # fine Sneaky gain at Q1
    e.check('c6_coarse_gain_neg', s_c0 < 0)
    e.check('c6_fine_gain_pos', s_f1 > 0)
    e.check('c6_full_support', all(a + b > 0 for a, b in zip(p6, Q6[0]))
            and all(a + b > 0 for a, b in zip(p6, Q6[1])))
    e.emit('c6_gain_c', s_c0, tex=frac_tex(s_c0))
    e.emit('c6_gain_f', s_f1, tex=frac_tex(s_f1))
    e.emit_table('c6_p', vec_tex(p6))
    e.emit_table('c6_Q0', vec_tex(Q6[0]))
    e.emit_table('c6_Q1', vec_tex(Q6[1]))
    e.emit_table('c6_pc', vec_tex(p6c))
    e.emit_table('c6_Q0c', vec_tex(Q6c[0]))
    e.emit_table('c6_Q1c', vec_tex(Q6c[1]))
    e.check('c6_coarse_exists', gain(d6c, report(p6c, Q6c[0])) < 0)
    e.check('c6_fine_exists', gain(d6, report(p6, Q6[1])) > 0)
    mc6, mf6 = strictly_worse(e, 'c6', p6c, Q6c[0], p6, Q6[1])
    emit_metric_pair(e, 'c6', mc6, mf6)

    # ---- Sharp constants: outward-rounded eight-decimal bounds ----
    scale = 10**8
    # (sqrt 2 - 1)/4 = (sqrt(2) - 1) / 4
    lo2, hi2 = isqrt_frac_bounds(2, scale)
    k4_lo = Fraction(lo2 - scale, 4 * scale)
    k4_hi = Fraction(hi2 - scale, 4 * scale)
    # floor/ceil to 8 decimals of the bracket (outward)
    k4_lo8 = Fraction(math.floor(k4_lo * scale), scale)
    k4_hi8 = Fraction(math.ceil(k4_hi * scale), scale)
    # lo <= (sqrt 2 - 1)/4 <= hi  <=>  (4 lo + 1)^2 <= 2 <= (4 hi + 1)^2
    e.check('k4_bracket',
            0 < 4 * k4_lo8 + 1 and (4 * k4_lo8 + 1)**2 <= 2
            and (4 * k4_hi8 + 1)**2 >= 2)
    emit_decimal(e, 'k4_lo', k4_lo8, 8)
    emit_decimal(e, 'k4_hi', k4_hi8, 8)
    # phi^-5 = (5 sqrt 5 - 11)/2 with sqrt(125) = 5 sqrt 5
    lo5, hi5 = isqrt_frac_bounds(125, scale)
    eleven = 2 * 5 + 1
    ph_lo = Fraction(lo5 - eleven * scale, 2 * scale)
    ph_hi = Fraction(hi5 - eleven * scale, 2 * scale)
    # phi^-1 = (sqrt 5 - 1)/2; its fifth power is (5 sqrt 5 - 11)/2 exactly
    golden = (Fraction(-1, 2), Fraction(1, 2))
    power = (ONE, ZERO)
    for _ in range(5):
        power = mul5(power, golden)
    e.check('phi5_closed_form', power == (Fraction(-11, 2), Fraction(5, 2)))
    ph_lo8 = Fraction(math.floor(ph_lo * scale), scale)
    ph_hi8 = Fraction(math.ceil(ph_hi * scale), scale)
    # lo <= (sqrt 125 - 11)/2 <= hi  <=>  (2 lo + 11)^2 <= 125 <= (2 hi + 11)^2
    e.check('phi5_bracket',
            0 < 2 * ph_lo8 + 11 and (2 * ph_lo8 + 11)**2 <= 125
            and (2 * ph_hi8 + 11)**2 >= 125)
    emit_decimal(e, 'phi5_lo', ph_lo8, 8)
    emit_decimal(e, 'phi5_hi', ph_hi8, 8)
    e.check('phi5_below_k4', ph_hi8 < k4_lo8)
    # the profile f(t) = (t - 8t^2/(2+t)^2)/2 peaks at t* = 2 sqrt 5 - 4
    # four-decimal floors, certified by squared rational inequalities
    tenk = 10**4
    ulp = Fraction(1, tenk)
    t_lo = Fraction(math.isqrt(20 * tenk**2) - 4 * tenk, tenk)
    # x <= 2 sqrt 5 - 4 < x + ulp  <=>  (x + 4)^2 <= 20 < (x + ulp + 4)^2
    e.check('tstar_floor', 0 < t_lo + 4 and (t_lo + 4)**2 <= 20
            and (t_lo + ulp + 4)**2 > 20)
    emit_decimal(e, 'tstar', t_lo, 4)
    u_lo = Fraction(7 * tenk - math.isqrt(45 * tenk**2) - 1, tenk)
    # x <= 7 - 3 sqrt 5 < x + ulp  <=>  (7 - x - ulp)^2 < 45 <= (7 - x)^2
    e.check('u0_floor', 0 < 7 - u_lo - ulp and (7 - u_lo - ulp)**2 < 45
            and (7 - u_lo)**2 >= 45)
    emit_decimal(e, 'u0', u_lo, 4)
    # floating-point sample checks of the sharpness families start here;
    # they print nothing
    phi = (1 + math.sqrt(5)) / 2
    t_star = 2 * math.sqrt(5) - 4
    f = lambda t: (t - 8 * t * t / (2 + t)**2) / 2
    grid = [i / 20000 for i in range(20001)]
    e.check('phi5_profile_max', max(f(t) for t in grid) <= f(t_star) + 1e-15)
    e.check('phi5_profile_value', abs(f(t_star) - phi**-5) < 1e-14)
    # tightness families at a sample perturbation, floating point
    k = math.sqrt(2) - 1
    b = (1 + k) / 4
    u = 1 - 2 * b
    for eps in (1e-3, 1e-5):
        qq = [u, b, b, 0]
        pp = [0, k * b, 1 - k * b - eps, eps]
        pq = [0, b - 3 * eps, b, u + 3 * eps]
        vv = [x / (x + y) if x + y > 0 else 1 for x, y in zip(pp, qq)]
        e.check('c8_fine_gain', sum((x - y) * w for x, y, w in zip(pq, pp, vv)) > 0)
        dropf = (b * (1 - k) - 3 * eps) / 2
        e.check('c8_drop', abs(dropf - (k / 4 - 1.5 * eps)) < 1e-12)
    def gain8(eps):
        qq = [u, b, b, 0]
        pp = [0, k * b, 1 - k * b - eps, eps]
        pq = [0, b - 3 * eps, b, u + 3 * eps]
        vv = [x / (x + y) if x + y > 0 else 1 for x, y in zip(pp, qq)]
        return sum((x - y) * w for x, y, w in zip(pq, pp, vv))

    h8 = 1e-7
    e.check('c8_gain_zero', abs(gain8(0)) < 1e-14)
    e.check('c8_gain_slope',
            abs((gain8(h8) - gain8(0)) / h8 - (7 * math.sqrt(2) - 6) / 2) < 1e-5)
    t = t_star
    b3 = (2 + t) / 4
    c3 = 1 - b3
    u0 = t * t / (b3 * (2 * c3 + t))
    e.check('c10_u0', abs(u0 - (7 - 3 * math.sqrt(5))) < 1e-12)
    e.check('c10_drop', abs((t - u0) / 2 - phi**-5) < 1e-12)
    for eps in (1e-3, 1e-5):
        qq = [b3, c3, 0]
        pp = [b3 - t, c3 + t - eps, eps]
        pq = [b3 - u0 - 3 * eps, c3, u0 + 3 * eps]
        vv = [x / (x + y) if x + y > 0 else 1 for x, y in zip(pp, qq)]
        e.check('c10_fine_gain', sum((x - y) * w for x, y, w in zip(pq, pp, vv)) > 0)
    def gain10(eps):
        qq = [b3, c3, 0]
        pp = [b3 - t, c3 + t - eps, eps]
        pq = [b3 - u0 - 3 * eps, c3, u0 + 3 * eps]
        vv = [x / (x + y) if x + y > 0 else 1 for x, y in zip(pp, qq)]
        return sum((x - y) * w for x, y, w in zip(pq, pp, vv))

    e.check('c10_gain_zero', abs(gain10(0)) < 1e-14)
    e.check('c10_gain_slope',
            abs((gain10(h8) - gain10(0)) / h8 - math.sqrt(5)) < 1e-5)
    e.check('c10_b_golden', abs(b3 - (math.sqrt(5) - 1) / 2) < 1e-15)
    # phi^-5 identity: (5r5-11)(2+t)^2 - t(2+t)^2 + 8t^2 = (r5+1-t)(t-t*)^2
    r5 = math.sqrt(5)
    for tt in (0.0, 0.25, 0.5, 1.0):
        lhs = (5 * r5 - 11) * (2 + tt)**2 - tt * (2 + tt)**2 + 8 * tt * tt
        rhs = (r5 + 1 - tt) * (tt - t_star)**2
        e.check('phi5_identity', abs(lhs - rhs) < 1e-12)

    # ---- Theorem C11: three-action cascade beats the universal bound ----
    pi11 = [0, 1, 1]
    th = Fraction(1, 1000)
    R11 = [[th * x for x in row] for row in
           ((110, 885, 5), (210, 575, 215), (320, 350, 330))]
    q11 = [Fraction(65000, 100000), Fraction(34999, 100000), Fraction(1, 100000)]
    for r in R11 + [q11]:
        e.check('c11_prob', sum(r) == 1 and min(r) >= 0)
    e.check('c11_full_support', min(q11) > 0)
    R11c = [push(pi11, r, 2) for r in R11]
    q11c = push(pi11, q11, 2)
    e.check('c11_coarse_unique', coarse_binary_unique_first(R11c, q11c))
    m11 = elimination_margins(R11, q11)
    for i, m in enumerate(m11):
        e.check(f'c11_margin_{i}', m > 0)
        e.emit(f'c11_margin_{i}', m, tex=frac_tex(m))
    fine_equilibrium_exists(e, 'c11', R11, q11)
    direct = gain(sub(R11[2], R11[0]), report(R11[0], q11))
    e.check('c11_direct_neg', direct < 0)
    e.emit('c11_direct', direct, tex=frac_tex(direct))
    a_c = bayes_acc(R11c[0], q11c)
    a_f = bayes_acc(R11[2], q11)
    drop11 = a_c - a_f
    e.emit('c11_acc_c', a_c, tex=frac_tex(a_c))
    e.emit('c11_acc_f', a_f, tex=frac_tex(a_f))
    e.emit('c11_drop', drop11, tex=frac_tex(drop11))
    emit_decimal(e, 'c11_drop_dec', drop11, 3)
    # 21/200 > (sqrt 2 - 1)/4  <=>  (4*21/200 + 1)^2 > 2
    e.check('c11_beats_k4', (4 * drop11 + 1)**2 > 2)
    e.check('c11_beats_k4_hi', drop11 > k4_hi8)
    for name, rows in (('c11_P', R11[0]), ('c11_R', R11[1]), ('c11_F', R11[2])):
        e.emit_table(name, vec_tex(rows))
    e.emit_table('c11_q', vec_tex(q11))
    e.emit_table('c11_Pc', vec_tex(R11c[0]))
    e.emit_table('c11_qc', vec_tex(q11c))

    # ---- Theorem C12: four-action cascade, all five metrics worse ----
    R12 = [[th * x for x in row] for row in
           ((105, 894, 1), (156, 732, 112), (227, 550, 223), (334, 340, 326))]
    q12 = [Fraction(66, 100), Fraction(34, 100), ZERO]
    for r in R12 + [q12]:
        e.check('c12_prob', sum(r) == 1 and min(r) >= 0)
    R12c = [push(pi11, r, 2) for r in R12]
    q12c = push(pi11, q12, 2)
    e.check('c12_coarse_unique', coarse_binary_unique_first(R12c, q12c))
    m12 = elimination_margins(R12, q12)
    for i, m in enumerate(m12):
        e.check(f'c12_margin_{i}', m > 0)
        e.emit(f'c12_margin_{i}', m, tex=frac_tex(m))
    fine_equilibrium_exists(e, 'c12', R12, q12)
    e.check('c12_no_null', all(r[2] > 0 for r in R12) and min(q12[:2]) > 0)
    direct12 = gain(sub(R12[3], R12[0]), report(R12[0], q12))
    e.check('c12_direct_neg', direct12 < 0)
    e.emit('c12_direct', direct12, tex=frac_tex(direct12))
    e.emit_table('c12_Pc', vec_tex(R12c[0]))
    e.emit_table('c12_qc', vec_tex(q12c))
    mc12, mf12 = strictly_worse(e, 'c12', R12c[0], q12c, R12[3], q12)
    emit_metric_pair(e, 'c12', mc12, mf12)
    drop12 = mc12['acc'] - mf12['acc']
    e.emit('c12_drop', drop12, tex=frac_tex(drop12))
    emit_decimal(e, 'c12_drop_dec', drop12, 4)
    e.check('c12_beats_k4', (4 * drop12 + 1)**2 > 2)
    e.check('c12_beats_c11', drop12 > drop11)
    for i, row in enumerate(R12):
        e.emit_table(f'c12_row{i}', vec_tex(row))
    e.emit_table('c12_q', vec_tex(q12))

    # ---- Theorem C15: arbitrary threshold Nash is not monotone ----
    tn = Fraction(1, 10)
    P15 = [[tn * x for x in (0, 6, 4)], [tn * x for x in (3, 2, 5)]]
    q15 = [tn * x for x in (4, 3, 3)]
    P15c = [push(pi11, r, 2) for r in P15]
    q15c = push(pi11, q15, 2)
    alpha = half

    def rule_payoff(p, qv, v):
        return alpha * gain(p, v) + (1 - alpha) * (1 - gain(qv, v))

    def bayes_rule(p, qv):
        out = []
        for a, b_ in zip(p, qv):
            e.check('c15_no_tie', a != b_)
            out.append(ONE if a > b_ else ZERO)
        return out

    vc = bayes_rule(P15c[0], q15c)
    vf_good = bayes_rule(P15[0], q15)
    vf_bad = bayes_rule(P15[1], q15)
    e.check('c15_rules', vc == [0, 1] and vf_good == [0, 1, 1]
            and vf_bad == [0, 0, 1])
    marg_c = gain(P15c[0], vc) - gain(P15c[1], vc)
    marg_good = gain(P15[0], vf_good) - gain(P15[1], vf_good)
    marg_bad = gain(P15[1], vf_bad) - gain(P15[0], vf_bad)
    for name, m in (('c15_marg_c', marg_c), ('c15_marg_good', marg_good),
                    ('c15_marg_bad', marg_bad)):
        e.check(name, m > 0)
        e.emit(name, m, tex=frac_tex(m))
    # coarse uniqueness: every Helpful mixture has first coarse mass below q
    e.check('c15_coarse_forced', max(r[0] for r in P15c) < q15c[0]
            and min(r[1] for r in P15c) > q15c[1])
    pay_c = rule_payoff(P15c[0], q15c, vc)
    pay_good = rule_payoff(P15[0], q15, vf_good)
    pay_bad = rule_payoff(P15[1], q15, vf_bad)
    e.check('c15_pay_acc_c', pay_c == bayes_acc(P15c[0], q15c))
    e.check('c15_pay_acc_f', pay_bad == bayes_acc(P15[1], q15))
    e.check('c15_drop', pay_bad < pay_c and pay_good == pay_c)
    e.emit('c15_pay_c', pay_c, tex=frac_tex(pay_c))
    e.emit('c15_pay_bad', pay_bad, tex=frac_tex(pay_bad))
    e.emit_table('c15_P0', vec_tex(P15[0]))
    e.emit_table('c15_P1', vec_tex(P15[1]))
    e.emit_table('c15_q', vec_tex(q15))
    e.emit_table('c15_Pc0', vec_tex(P15c[0]))
    e.emit_table('c15_Pc1', vec_tex(P15c[1]))
    e.emit_table('c15_qc', vec_tex(q15c))

    # ---- C3: singleton coarse alphabet values ----
    one = [ONE]
    e.check('c3_values', bayes_acc(one, one) == half
            and brier(one, one) == Fraction(1, 4)
            and helpful(one, one) == half and sneaky(one, one) == half)
    # exp(-2 log loss) = 1/4 exactly, that is, log loss = log 2
    e.check('c3_log_loss', log_power_product(one, one, 1) == Fraction(1, 4))

    e.save()


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""
Independent computational verification suite for HLTH-20152:
Resolution of Survival Paradoxes in Epidemiology (Efird et al., Frontiers in Public Health, 2013).

Verifies all four interlocking theorems formalized in SurvivalParadoxResolution.lean:
  1. Theorem 1: Sharp Non-Parametric Collider-Stratification Bound (10,000 random models, m = 2..12),
     exact equality attainment, and strict improvement over Ding-VanderWeele / Smith-VanderWeele.
  2. Theorem 2: Logistic Three-Factor Contraction Law (5,000 random no-interaction logistic models),
     exact equality attainment, and quantitative Obesity-Paradox ceiling table (M = 2..12).
  3. Theorem 3: Competing-Causes (Sufficient-Component-Cause) unboundedness kappa_S -> infinity
     as p0 -> 0 and exact rational paradox witness (RR_true = 1.2 -> RR_obs = 0.7631 < 0.8).
  4. Theorem 4: Dynamic Frailty-Depletion Hazard Crossover (HR_0 = 1.5 -> HR_1 = 0.9019 < 1)
     versus unconditional Cumulative-Survival immunity across t = 0..15.
"""

from fractions import Fraction
import math
import random


def obs_rr_float(pi, s0, s1, r0, r1):
    d0 = sum(p * a for p, a in zip(pi, s0))
    d1 = sum(p * a for p, a in zip(pi, s1))
    n0 = sum(p * a * r for p, a, r in zip(pi, s0, r0))
    n1 = sum(p * a * r for p, a, r in zip(pi, s1, r1))
    return (n1 / d1) / (n0 / d0)


def verify_theorem_1():
    rng = random.Random(20152)
    min_ratio_margin = float("inf")
    max_dv_gap = 0.0
    for trial in range(10000):
        m = rng.randint(2, 12)
        alpha = rng.uniform(1.01, 4.0)
        beta = rng.uniform(1.01, 4.0)
        rho = rng.uniform(0.5, 3.0)
        c_min = rng.uniform(0.1, 2.0)
        r_min = rng.uniform(0.01, 0.2)
        pi = [rng.uniform(0.01, 10.0) for _ in range(m)]
        s0 = [rng.uniform(0.01, 0.5) for _ in range(m)]
        c = [c_min * rng.uniform(1.0, alpha * alpha) for _ in range(m)]
        s1 = [a * ci for a, ci in zip(s0, c)]
        r0 = [r_min * rng.uniform(1.0, beta * beta) for _ in range(m)]
        r1 = [rho * ri * rng.uniform(1.0, 1.3) for ri in r0]
        rr = obs_rr_float(pi, s0, s1, r0, r1)
        sharp_lb = ((alpha + beta) / (alpha * beta + 1.0)) ** 2
        margin = (rr / rho) - sharp_lb
        assert margin >= -1e-12, f"Theorem 1 violated at trial {trial}: {margin}"
        if margin < min_ratio_margin:
            min_ratio_margin = margin
        bf_sharp = ((alpha * beta + 1.0) / (alpha + beta)) ** 2
        bf_dv = (alpha * alpha * beta * beta) / (alpha * alpha + beta * beta - 1.0)
        assert bf_sharp < bf_dv, "Strict improvement over Smith-VanderWeele failed"
        max_dv_gap = max(max_dv_gap, bf_dv - bf_sharp)

    # Exact attainment check over Q
    for a_num, a_den, b_num, b_den in [(3, 2, 2, 1), (2, 1, 2, 1), (5, 2, 3, 1)]:
        alpha = Fraction(a_num, a_den)
        beta = Fraction(b_num, b_den)
        rho = Fraction(6, 5)
        pi = [beta, alpha]
        s0 = [Fraction(1), Fraction(1)]
        s1 = [alpha * alpha, Fraction(1)]
        r0 = [Fraction(1), beta * beta]
        r1 = [rho, rho * beta * beta]
        d0 = sum(p * a for p, a in zip(pi, s0))
        d1 = sum(p * a for p, a in zip(pi, s1))
        n0 = sum(p * a * r for p, a, r in zip(pi, s0, r0))
        n1 = sum(p * a * r for p, a, r in zip(pi, s1, r1))
        rr = (n1 / d1) / (n0 / d0)
        expected = ((alpha + beta) / (alpha * beta + 1)) ** 2
        assert rr / rho == expected, f"Exact attainment failed: {rr / rho} != {expected}"

    print("[PASS] Theorem 1 (10,000 random multi-stratum collider models + exact Q attainment)")
    print(f"       min(obsRR/rho - sharp_lb) = {min_ratio_margin:.6e}, max(BF_DV - BF_sharp) = {max_dv_gap:.4f}")
    print("       Sharpness comparison vs Ding/Smith-VanderWeele (kappa_S = Gamma_Y = K):")
    print(f"       {'K':>4} | {'BF_sharp':>10} | {'BF_DV':>10} | {'E_paradox':>10} | {'E_DV':>10}")
    for K in [2, 3, 4, 6, 9]:
        a = math.sqrt(K)
        bf_s = ((a * a + 1.0) / (2.0 * a)) ** 2
        bf_d = (K * K) / (2.0 * K - 1.0)
        # For BF = K_target = 1.5, E_paradox vs E_DV; here show E-value needed to explain BF = bf_s
        e_p = 2.0 * bf_s - 1.0 + 2.0 * math.sqrt(bf_s * (bf_s - 1.0))
        e_d = bf_s + math.sqrt(bf_s * (bf_s - 1.0))
        print(f"       {K:>4} | {bf_s:>10.4f} | {bf_d:>10.4f} | {e_p:>10.4f} | {e_d:>10.4f}")


def verify_theorem_2():
    rng = random.Random(20153)
    min_margin = float("inf")
    for trial in range(5000):
        m = rng.randint(2, 10)
        a = rng.uniform(1.01, 3.5)
        b = rng.uniform(1.01, 3.5)
        g = rng.uniform(1.01, 3.5)
        theta0 = 10.0 ** rng.uniform(-3.0, 2.0)
        rho = rng.uniform(0.5, 3.0)
        r_min = rng.uniform(0.01, 0.2)
        pi = [rng.uniform(0.01, 10.0) for _ in range(m)]
        theta = [rng.uniform(1.0, b * b) for _ in range(m)]
        s0 = [(th * theta0) / (1.0 + th * theta0) for th in theta]
        s1 = [(a * a * th * theta0) / (1.0 + a * a * th * theta0) for th in theta]
        r0 = [r_min * rng.uniform(1.0, g * g) for _ in range(m)]
        r1 = [rho * ri * rng.uniform(1.0, 1.2) for ri in r0]
        rr = obs_rr_float(pi, s0, s1, r0, r1)
        sharp_lb = ((a * b + a * g + b * g + 1.0) / (a * b * g + a + b + g)) ** 2
        margin = (rr / rho) - sharp_lb
        assert margin >= -1e-12, f"Theorem 2 violated at trial {trial}: {margin}"
        min_margin = min(min_margin, margin)

    # Exact attainment check over Q
    for a_v, b_v, g_v in [(Fraction(2), Fraction(2), Fraction(2)), (Fraction(3, 2), Fraction(2), Fraction(5, 2))]:
        rho = Fraction(6, 5)
        theta0 = Fraction(1) / (a_v * b_v)
        theta = [Fraction(1), b_v * b_v]
        s0 = [(th * theta0) / (1 + th * theta0) for th in theta]
        s1 = [(a_v * a_v * th * theta0) / (1 + a_v * a_v * th * theta0) for th in theta]
        pi = [g_v * b_v * (a_v + b_v) * (a_v * b_v + 1), (a_v * b_v + 1) * (a_v + b_v)]
        r0 = [Fraction(1), g_v * g_v]
        r1 = [rho, rho * g_v * g_v]
        d0 = sum(p * x for p, x in zip(pi, s0))
        d1 = sum(p * x for p, x in zip(pi, s1))
        n0 = sum(p * x * r for p, x, r in zip(pi, s0, r0))
        n1 = sum(p * x * r for p, x, r in zip(pi, s1, r1))
        rr = (n1 / d1) / (n0 / d0)
        expected = ((a_v * b_v + a_v * g_v + b_v * g_v + 1) / (a_v * b_v * g_v + a_v + b_v + g_v)) ** 2
        assert rr / rho == expected, f"Theorem 2 exact attainment failed: {rr / rho} != {expected}"

    print("\n[PASS] Theorem 2 (5,000 random no-interaction logistic models + exact Q attainment)")
    print(f"       min(obsRR/rho - sharp_lb) = {min_margin:.6e}")
    print("       Obesity-Paradox Logistic Ceiling Table (M = OR_AS = OR_US = Gamma_Y, rho = 1.2):")
    print(f"       {'M':>4} | {'BF_max(M)':>12} | {'min RR_obs':>10} | {'Flips to <1.0?':>15} | {'Flips to <0.8?':>15}")
    for M in [2, 3, 4, 5, 7, 8, 9, 12]:
        bf = Fraction(M * (M + 3) ** 2, (3 * M + 1) ** 2)
        min_rr = Fraction(6, 5) / bf
        print(f"       {M:>4} | {float(bf):>12.6f} | {float(min_rr):>10.4f} | {str(min_rr < 1):>15} | {str(min_rr < Fraction(4, 5)):>15}")
    assert Fraction(4 * 7 * 7, 13 * 13) < Fraction(6, 5)
    assert Fraction(7 * 10 * 10, 22 * 22) < Fraction(3, 2)


def verify_theorem_3():
    # Exact rational witness
    p0 = Fraction(1, 100)
    pA = Fraction(1, 10)
    pU = Fraction(1, 10)
    s00 = p0
    s10 = 1 - (1 - p0) * (1 - pA)
    s01 = 1 - (1 - p0) * (1 - pU)
    s11 = 1 - (1 - p0) * (1 - pA) * (1 - pU)
    kappa = (s10 * s01) / (s00 * s11)
    assert kappa > (pA * pU) / p0

    pi = [Fraction(3, 4), Fraction(1, 4)]
    s0 = [s00, s01]
    s1 = [s10, s11]
    r0 = [Fraction(1, 5), Fraction(4, 5)]
    rho = Fraction(6, 5)
    r1 = [rho * r for r in r0]
    d0 = sum(p * x for p, x in zip(pi, s0))
    d1 = sum(p * x for p, x in zip(pi, s1))
    n0 = sum(p * x * r for p, x, r in zip(pi, s0, r0))
    n1 = sum(p * x * r for p, x, r in zip(pi, s1, r1))
    rr = (n1 / d1) / (n0 / d0)
    assert rr == Fraction(4667898, 6117415), f"Unexpected exact RR: {rr}"
    assert rr < Fraction(4, 5)

    print("\n[PASS] Theorem 3 (Competing-Causes Unboundedness & Exact Q Paradox Witness)")
    print(f"       Exact witness (p0=0.01, pA=pU=0.10, rho=1.2): kappa_S = {float(kappa):.4f}, RR_obs = {rr} = {float(rr):.6f} < 0.8")
    print("       Divergence as p0 -> 0 (pA = pU = 0.10):")
    for exp in [1, 2, 3, 4]:
        p0_val = Fraction(1, 10 ** exp)
        s00_v = p0_val
        s10_v = 1 - (1 - p0_val) * (1 - pA)
        s01_v = 1 - (1 - p0_val) * (1 - pU)
        s11_v = 1 - (1 - p0_val) * (1 - pA) * (1 - pU)
        k_v = (s10_v * s01_v) / (s00_v * s11_v)
        lb_v = (pA * pU) / p0_val
        assert k_v > lb_v
        print(f"       p0 = 1e-{exp}: kappa_S = {float(k_v):>10.4f} > pA*pU/p0 = {float(lb_v):>8.2f}")


def verify_theorem_4():
    pi = [Fraction(1, 2), Fraction(1, 2)]
    h0 = [Fraction(1, 10), Fraction(3, 5)]
    h1 = [Fraction(3, 20), Fraction(9, 10)]

    print("\n[PASS] Theorem 4 (Dynamic Frailty-Depletion Hazard Crossover vs. Cumulative-Survival Immunity)")
    print(f"       {'t':>2} | {'S0(t)':>10} | {'S1(t)':>10} | {'haz0(t)':>10} | {'haz1(t)':>10} | {'HR(t)':>10}")
    for t in range(16):
        s0_t = sum(p * ((1 - h) ** t) for p, h in zip(pi, h0))
        s1_t = sum(p * ((1 - h) ** t) for p, h in zip(pi, h1))
        hz0_t = sum(p * ((1 - h) ** t) * h for p, h in zip(pi, h0)) / s0_t
        hz1_t = sum(p * ((1 - h) ** t) * h for p, h in zip(pi, h1)) / s1_t
        hr_t = hz1_t / hz0_t
        if t >= 1:
            assert s1_t < s0_t, f"Cumulative survival crossed at t={t}"
        if t == 0:
            assert hz0_t == Fraction(7, 20) and hz1_t == Fraction(21, 40)
            assert hz0_t < hz1_t
        if t == 1:
            assert hz0_t == Fraction(33, 130) and hz1_t == Fraction(87, 380)
            assert hz1_t < hz0_t
        if t <= 8 or t == 15:
            print(f"       {t:>2} | {float(s0_t):>10.6f} | {float(s1_t):>10.6f} | {float(hz0_t):>10.6f} | {float(hz1_t):>10.6f} | {float(hr_t):>10.6f}")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    print("\nALL FOUR THEOREMS VERIFIED SUCCESSFULLY (EXIT 0).")

#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-20742:
Complete resolution of Open Problems 1 and 2 from
A. Kashuri & R. Liko, J. Math. Inequal. 10(3) (2016), 877-883 (DOI: 10.7153/jmi-10-70).
"""

from fractions import Fraction
import math
import random


def trapz(xs, ys):
    total = 0.0
    for i in range(len(xs) - 1):
        total += 0.5 * (ys[i] + ys[i + 1]) * (xs[i + 1] - xs[i])
    return total


def check_tail_numeric(xs, fs, m):
    diff = [f ** m - x ** m for x, f in zip(xs, fs)]
    tail = 0.0
    min_tail = 0.0
    for i in range(len(xs) - 2, -1, -1):
        tail += 0.5 * (diff[i] + diff[i + 1]) * (xs[i + 1] - xs[i])
        if tail < min_tail:
            min_tail = tail
    return min_tail >= -1e-11


def verify_theorem_b_exact_refutation():
    """Exact rational verification of the refutation of Kashuri & Liko Theorem 2.1 Case 1."""
    a = Fraction(0)
    b = Fraction(7, 5)
    alpha = 2
    beta = 2
    lam = 2

    assert beta > 1 and alpha > 0
    assert lam == Fraction(alpha + beta, beta)  # inside [1, 1 + alpha/beta]

    kl_lhs = (b - a) ** (alpha + 2) / (alpha + 2)
    assert kl_lhs == Fraction(2401, 2500)
    assert kl_lhs <= 1, f"Expected KL Case 1 condition <= 1, got {kl_lhs}"

    # For f(x) = x - a on [0, 7/5], tail condition holds with equality.
    I_val = (b - a) ** (alpha + beta + 1) / (alpha + beta + 1)
    J_val = I_val
    assert I_val == Fraction(16807, 15625)
    assert I_val < J_val ** lam, f"Expected I < J^2, got {I_val} vs {J_val ** lam}"
    print("[PASS] Theorem B: Exact rational refutation of Kashuri & Liko Theorem 2.1 Case 1")
    print(f"       a=0, b=7/5, alpha=2, beta=2, lam=2: KL={kl_lhs} <= 1, I={I_val} < J^2={J_val ** 2}")


def verify_open_problem_1_characterization():
    """Verify sufficiency and necessity of Open Problem 1 characterization across all regimes."""
    random.seed(20742)
    N = 300

    # 1. Sufficiency tests across all 3 valid regimes:
    #    (i) lam = 1 (any C), (ii) 1 < lam <= 1 + alpha/beta with C <= 1, (iii) lam < 1 with C >= 1
    valid_configs = [
        (0.8, 1.0, 2.0, 1.5),   # C < 1, lam = 1 + alpha/beta
        (1.2, 2.0, 3.0, 1.6),   # C < 1, 1 < lam < 1 + alpha/beta
        (2.5, 1.0, 2.0, 1.0),   # C > 1, lam = 1
        (2.5, 1.0, 2.0, 0.5),   # C > 1, 0 < lam < 1
        (2.5, 1.0, 2.0, 0.0),   # C > 1, lam = 0
        (2.5, 1.0, 2.0, -1.5),  # C > 1, lam < 0
        (0.9, 0.5, 0.5, 2.0),   # beta in (0,1), C < 1, lam = 1 + alpha/beta
        (2.2, 0.4, 0.6, 0.25),  # beta in (0,1), C > 1, lam < 1
    ]
    total_valid_checks = 0
    for L, alpha, beta, lam in valid_configs:
        C = (L ** (alpha + beta + 1)) / (alpha + beta + 1)
        assert lam <= 1.0 + alpha / beta + 1e-12
        assert C ** (lam - 1.0) <= 1.0 + 1e-12
        m = min(1.0, beta)
        xs = [L * i / N for i in range(N + 1)]
        for _ in range(25):
            c1 = random.uniform(0.0, 2.0)
            c2 = random.uniform(-0.4, 1.2)
            freq = random.uniform(1.0, 5.0)
            raw = [max(0.0, (x ** m) * (1.0 + c1 * math.sin(freq * x / L) ** 2) + c2 * (x / L - 0.35)) for x in xs]
            diff = [raw[i] - xs[i] ** m for i in range(N + 1)]
            tail = 0.0
            max_shift = 0.0
            for i in range(N - 1, -1, -1):
                tail += 0.5 * (diff[i] + diff[i + 1]) * (xs[i + 1] - xs[i])
                if tail < 0:
                    needed = (-tail) / (L - xs[i])
                    if needed > max_shift:
                        max_shift = needed
            if max_shift > 0:
                raw = [r + max_shift + 0.01 for r in raw]
            fs = [r ** (1.0 / m) for r in raw]
            assert check_tail_numeric(xs, fs, m)
            I_val = trapz(xs, [f ** (alpha + beta) for f in fs])
            J_val = trapz(xs, [(x ** alpha) * (f ** beta) for x, f in zip(xs, fs)])
            assert I_val >= J_val ** lam - 1e-5, (
                f"Sufficiency failed at L={L}, alpha={alpha}, beta={beta}, lam={lam}: "
                f"I={I_val}, J^lam={J_val ** lam}"
            )
            total_valid_checks += 1

    # 2. Necessity tests (explicit witnesses f(x) = c * (x - a) with c >= 1)
    invalid_configs = [
        (0.8, 1.0, 2.0, 1.51),  # lam > 1 + alpha/beta = 1.5
        (1.0, 3.0, 2.0, 2.6),   # lam > 1 + alpha/beta = 2.5
        (1.4, 2.0, 2.0, 2.0),   # lam = 2 > 1, C > 1
        (2.0, 1.0, 1.0, 1.2),   # lam > 1, C > 1
        (0.5, 1.0, 1.0, 0.5),   # lam < 1, C < 1
        (0.5, 2.0, 1.0, -1.0),  # lam < 1, C < 1
    ]
    for L, alpha, beta, lam in invalid_configs:
        C = (L ** (alpha + beta + 1)) / (alpha + beta + 1)
        if lam > 1.0 + alpha / beta:
            # Choose c > max(1, C^((1 - lam)/(beta*lam - alpha - beta)))
            exp_gap = beta * lam - (alpha + beta)
            c = max(2.0, (C ** ((1.0 - lam) / exp_gap)) * 2.0)
        else:
            c = 1.0
        I_val = (c ** (alpha + beta)) * C
        J_val = (c ** beta) * C
        assert I_val < J_val ** lam, (
            f"Expected necessity counterexample for L={L}, alpha={alpha}, beta={beta}, lam={lam}"
        )

    print(f"[PASS] Theorem A: Open Problem 1 characterization verified ({total_valid_checks} valid + {len(invalid_configs)} invalid configs)")


def verify_open_problem_2_characterization():
    """Verify sufficiency and necessity of Open Problem 2 universal characterization (delta = lam >= 1)."""
    random.seed(20742)
    N = 300

    # 1. Sufficiency: delta = lam >= 1 on nontrivial increasing/convex functions
    #    f(x) = 1 + a1*x, h(x) = (1 + a1*x) * (1 + a2*x) so f/h = 1/(1+a2*x) is decreasing,
    #    g(x) = 1 + a3*x^2 increasing, phi(t) = t^p (p >= 1) convex with phi(0) = 0.
    valid_checks = 0
    for delta in [1.0, 1.5, 2.0, 3.5]:
        for _ in range(20):
            a = random.uniform(0.0, 2.0)
            b = a + random.uniform(0.3, 3.0)
            a1 = random.uniform(0.1, 2.0)
            a2 = random.uniform(0.1, 2.0)
            a3 = random.uniform(0.1, 2.0)
            p = random.uniform(1.0, 3.0)
            xs = [a + (b - a) * i / N for i in range(N + 1)]
            fs = [1.0 + a1 * (x - a) for x in xs]
            hs = [f * (1.0 + a2 * (x - a)) for f, x in zip(fs, xs)]
            gs = [1.0 + a3 * (x - a) ** 2 for x in xs]
            If = trapz(xs, fs)
            Ih = trapz(xs, hs)
            IA = trapz(xs, [(f ** p) * g for f, g in zip(fs, gs)])
            IB = trapz(xs, [(h ** p) * g for h, g in zip(hs, gs)])
            lhs = If / Ih
            rhs = (IA ** delta) / (IB ** delta)
            assert lhs >= rhs - 1e-8, f"Open Problem 2 sufficiency failed: {lhs} < {rhs}"
            valid_checks += 1

    # 2. Necessity: exact rational witnesses for delta != lam and for delta = lam < 1
    #    Case delta != lam: f = h = 1, phi(t) = t, g = kappa on [0, 1] -> LHS = 1, RHS = kappa^(delta - lam)
    for delta, lam in [(2, 1), (1, 2), (3, 1), (0, 1), (-1, 1), (1, -1)]:
        kappa = Fraction(2) if delta > lam else Fraction(1, 2)
        lhs = Fraction(1)
        rhs = (kappa ** delta) / (kappa ** lam)
        assert lhs < rhs, f"Expected failure for delta={delta}, lam={lam}"

    #    Case delta = lam < 1: f = 1, h = 2, g = 1, phi(t) = t on [0, 1] -> LHS = 1/2, RHS = (1/2)^delta
    for delta in [0.5, 0.0, -1.0, -2.0]:
        lhs = 0.5
        rhs = 0.5 ** delta
        assert lhs < rhs, f"Expected failure for delta=lam={delta}"

    print(f"[PASS] Theorem C: Open Problem 2 universal characterization verified ({valid_checks} valid + exact necessity witnesses)")


def main():
    verify_theorem_b_exact_refutation()
    verify_open_problem_1_characterization()
    verify_open_problem_2_characterization()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()

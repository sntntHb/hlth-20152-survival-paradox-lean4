# HLTH-20152: Formal Resolution of Survival Paradoxes in Epidemiology (Lean 4)

[![Verify Lean 4](https://github.com/sntntHb/hlth-20152-survival-paradox-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/hlth-20152-survival-paradox-lean4/actions/workflows/verify-lean4.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25320542.svg)](https://doi.org/10.5281/zenodo.25320542)

Machine-checked, standalone **Lean 4** (`leanprover/lean4:v4.36.0`, zero external dependencies, `Init`-only) resolution of the open problem **HLTH-20152** (*"Grand Challenge: Understanding Survival Paradoxes in Epidemiology"*, Jimmy T. Efird, Wesley T. O'Neal, Whitney L. Kennedy, and Alan P. Kypson, *Frontiers in Public Health* **1**, 3 (2013), `doi:10.3389/fpubh.2013.00003`).

## Epidemiological Problem & Motivation

In clinical epidemiology and social medicine, harmful exposures frequently appear protective in stratified or longitudinal analyses—most famously the **obesity paradox** in cardiovascular disease, heart failure, diabetes, and chronic kidney disease, and the **low birth-weight paradox** in perinatal epidemiology. Two central methodological debates have persisted:

1. **Quantifying pure collider-stratification bias:** How strong can index-event / collider-stratification bias actually be across arbitrary multi-stratum unmeasured frailty distributions, and why do logistic-model studies (e.g., Sperrin et al., 2016) conclude collider bias is too weak to explain the obesity paradox while competing-causes studies (e.g., Banack & Kaufman, 2014) readily produce full risk-ratio reversals?
2. **Longitudinal hazard inversion vs. cumulative survival:** When a harmful exposure obeys proportional hazards within every frailty stratum, can the marginal hazard ratio invert below $1$ over follow-up, and which estimand remains immune to this reversal?

## Main Formalized Theorems (`SurvivalParadoxResolution.lean`)

All theorems are proved over an arbitrary linearly ordered field `K` (and concrete rational witnesses over `RatQ`), with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

| # | Lean 4 Theorem | Mathematical Statement & Epidemiological Meaning |
|---|---|---|
| **1** | `collider_paradox_sharp_bound` (+ Corollaries `1a`, `1b`, `1c`) | For any $m$-stratum latent frailty $U$ ($A \perp U$), true causal risk ratio $\ge \rho > 0$, selection-interaction span $\kappa_S \le \alpha^2$, and mortality span $\Gamma_Y \le \beta^2$ ($\alpha, \beta \ge 1$): $$\frac{\mathrm{RR}_{\mathrm{obs}}}{\rho} \ge \left(\frac{\alpha + \beta}{\alpha \beta + 1}\right)^2 \quad \Longleftrightarrow \quad \mathrm{BF} = \frac{\rho}{\mathrm{RR}_{\mathrm{obs}}} \le \left(\frac{\alpha\beta + 1}{\alpha + \beta}\right)^2.$$ Strictly sharper than the Ding–VanderWeele / Smith–VanderWeele bound $\alpha^2\beta^2 / (\alpha^2+\beta^2-1)$ for all $\alpha, \beta > 1$ (`collider_paradox_strictly_sharper_than_dv`), exact when $\alpha = 1$ (multiplicative selection yields **zero** collider bias, `multiplicative_selection_zero_bias`), and attained with exact equality by a 2-stratum population (`collider_paradox_exact_attainment`). Implies the exact **Paradox E-value** $E_{\mathrm{paradox}}(B) = 2B - 1 + 2\sqrt{B(B-1)} = 2 E_{\mathrm{DV}}(B) - 1$. |
| **2** | `logistic_three_factor_contraction_law`, `logistic_three_factor_exact_attainment`, `three_factor_tanh_identity`, `obesity_paradox_logistic_impossibility` | Under any no-interaction logistic incidence model ($\mathrm{OR}_{AS} = a^2$, $\mathrm{OR}_{US} = b^2$, arbitrary baseline prevalence $\theta_0 > 0$) and mortality span $\Gamma_Y = g^2$: $$\frac{\mathrm{RR}_{\mathrm{obs}}}{\rho} \ge \left(\frac{ab + ag + bg + 1}{abg + a + b + g}\right)^2 \quad \Longleftrightarrow \quad \frac{\sqrt{\mathrm{BF}}-1}{\sqrt{\mathrm{BF}}+1} \le \frac{a-1}{a+1}\cdot\frac{b-1}{b+1}\cdot\frac{g-1}{g+1}.$$ For symmetric strength $M = a^2 = b^2 = g^2$, $\mathrm{BF}_{\max}(M) = \frac{M(M+3)^2}{(3M+1)^2}$: at $M = 4$, $\mathrm{BF}_{\max}(4) = 196/169 < 1.2$ (cannot flip $\rho = 1.2$ even to null); at $M = 7$, $\mathrm{BF}_{\max}(7) = 700/484 < 1.5$ (cannot flip $\rho = 1.2$ to $\mathrm{RR}_{\mathrm{obs}} = 0.8$). |
| **3** | `competing_causes_kappa_unbounded`, `competing_causes_paradox_witness` | Under independent sufficient-component-cause incidence $s_{a,u} = 1 - (1-p_0)(1-p_A)^a(1-p_U)^u$, the selection-interaction ratio obeys $\kappa_S > p_A p_U / p_0 \to \infty$ as $p_0 \to 0$. At $p_0 = 1/100$, $p_A = p_U = 1/10$, $\rho = 6/5 = 1.2$, an explicit rational population achieves $\mathrm{RR}_{\mathrm{obs}} = \frac{4667898}{6117415} \approx 0.7631 < 0.8$. This reconciles the Sperrin vs. Banack–Kaufman debate: the mechanism is entirely governed by the **incidence link function** (logistic bounded contraction vs. competing-causes unbounded $\kappa_S$). |
| **4** | `cumulative_survival_never_crosses`, `homogeneous_hazard_never_crosses`, `frailty_depletion_hazard_crossover_witness` | Under discrete-time survival with arbitrary $m$-stratum frailty, if $h_0(j) < h_1(j)$ in every stratum, then **cumulative survival** strictly obeys $S_1(t) < S_0(t)$ for all $t \ge 1$ unconditionally (paradox-proof). In contrast, under exact proportional hazards $\rho = 3/2 > 1$, the conditional hazard ratio inverts from $\mathrm{HR}(0) = 1.500$ to $\mathrm{HR}(1) = \frac{87/380}{33/130} \approx 0.9019 < 1$ via differential depletion of high-frailty individuals. |

## Verification

### 1. Lean 4 Kernel Verification (Zero External Dependencies)
```bash
lean --version   # leanprover/lean4:v4.36.0
lean SurvivalParadoxResolution.lean
```

### 2. Independent Python Verification Suite (Pure Stdlib)
```bash
python3 verify_all.py
```

## Files
- `lean-toolchain`: Pins `leanprover/lean4:v4.36.0`.
- `SurvivalParadoxResolution.lean`: Complete standalone Lean 4 formalization of Theorems 1–4 and all corollaries.
- `verify_all.py`: Independent randomized and exact-rational verification script (10,000 collider models, 5,000 logistic models, competing-causes divergence, longitudinal frailty trajectories).

## Citation & DOI
- **Zenodo Record:** https://zenodo.org/records/25320542
- **Version DOI (`v1.0.0`):** `10.5281/zenodo.25320542`
- **Concept DOI (all versions):** `10.5281/zenodo.25320541`
- See `CITATION.cff` for machine-readable citation metadata.

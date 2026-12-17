/-!
# Complete Formal Resolution of Unsolved Science Problem `HLTH-20152`
# (Grand Challenge: Understanding Survival Paradoxes in Epidemiology)

Target reference:
Jimmy T. Efird, Wesley T. O'Neal, Whitney L. Kennedy, and Alan P. Kypson,
"Grand Challenge: Understanding Survival Paradoxes in Epidemiology",
*Frontiers in Public Health* **1**, 3 (2013), `doi:10.3389/fpubh.2013.00003`.

This standalone Lean 4.36.0 module (`Init`-only, zero external dependencies,
zero `sorry` / `admit` / `axiom` / `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) establishes a unified, sharp,
algebraically verified theory of survival paradoxes in epidemiology:

1. **Theorem 1 — Sharp Non-Parametric Collider-Stratification Bound (All `m ≥ 1`):**
   `collider_paradox_sharp_bound`, `multiplicative_selection_zero_bias`,
   `collider_paradox_strictly_sharper_than_dv`, and `collider_paradox_exact_attainment`
   prove the exact attainable lower bound
   `RR_obs / ρ ≥ ((α + β) / (α * β + 1))²`
   (equivalently `BF ≤ ((α * β + 1) / (α + β))²`, strictly sharper than the
   Ding–VanderWeele / Smith–VanderWeele bounding factor `α² β² / (α² + β² - 1)`
   for all `α, β > 1`, and attained with equality by an explicit 2-stratum cohort).

2. **Theorem 2 — Logistic Three-Factor Contraction Law & Obesity-Paradox Ceiling:**
   `logistic_selection_interaction_sharp_bound`, `logistic_three_factor_contraction_law`,
   `logistic_three_factor_exact_attainment`, and `obesity_paradox_logistic_impossibility`
   prove that under any no-interaction logistic disease-incidence model with
   `OR_AS = a²`, `OR_US = b²`, and mortality span `Γ_Y = g²`,
   `(√BF - 1)/(√BF + 1) ≤ ((a-1)/(a+1)) * ((b-1)/(b+1)) * ((g-1)/(g+1))`
   (100% sharp). In particular, under symmetric strength `M = a² = b² = g²`,
   `BF_max(M) = M (M + 3)² / (3M + 1)²`, proving analytically that pure
   no-interaction logistic collider bias cannot invert `ρ = 1.2` into `RR_obs = 0.8`
   even at `M = 7` (`700/484 < 3/2`).

3. **Theorem 3 — Competing-Causes Unboundedness & Exact Paradox Witness:**
   `competing_causes_kappa_unbounded` and `competing_causes_paradox_witness`
   prove that under Rothman's independent sufficient-component-cause incidence
   `s_{a,u} = 1 - (1 - p0)(1 - pA)^a (1 - pU)^u`, the interaction ratio diverges
   as `κ_S > pA * pU / p0 → ∞` when `p0 → 0`, and an explicit rational witness
   (`p0 = 1/100, pA = pU = 1/10, Γ_Y = 4, ρ = 6/5`) completely inverts true harm
   `ρ = 1.2` into `RR_obs = 4667898 / 6117415 ≈ 0.7631 < 0.8`.

4. **Theorem 4 — Dynamic Frailty-Depletion Hazard Crossover vs. Cumulative-Survival Immunity:**
   `cumulative_survival_never_crosses`, `homogeneous_hazard_never_crosses`, and
   `frailty_depletion_hazard_crossover_witness` prove that under strictly harmful
   individual hazards `h0 j < h1 j` across all latent strata `j`, cumulative
   survival `S1(t) < S0(t)` NEVER crosses for any `t ≥ 1`, whereas period-specific
   conditional hazard ratios CAN invert below `1` even under exact proportional
   hazards (`ρ = 3/2`) after a single period (`t = 1`).
-/

set_option maxRecDepth 8192

namespace HLTH20152

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldCore

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * OrderedField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right' c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : OrderedField.inv b * (b * c) = OrderedField.inv b * 0 := congrArg (fun x => OrderedField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : OrderedField.inv (c / d) * ((c / d) * (b * c)) = OrderedField.inv (c / d) * 0 :=
      congrArg (fun x => OrderedField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := OrderedField.lt_trans 0 a b ha hab
    simp only [powK]
    exact OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (OrderedField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (OrderedField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ## Section 2: Weighted Reverse-Chebyshev Inequality (All `m ≥ 1`) -/

private def tri1RemExpr : PExpr :=
  -- vars: 0=x (a-1), 1=y (b-1), 2=l0, 3=l1, 4=l2
  let x := PExpr.var 0; let y := PExpr.var 1
  let l0 := PExpr.var 2; let l1 := PExpr.var 3; let l2 := PExpr.var 4
  let a := PExpr.const 1 +p x; let b := PExpr.const 1 +p y
  let W := l0 +p l1 +p l2
  let a2m1 := a *p a -p PExpr.const 1; let b2m1 := b *p b -p PExpr.const 1
  let u := W +p l1 *p a2m1; let v := W +p l2 *p b2m1
  let ab1 := a *p b +p PExpr.const 1; let apb := a +p b
  let lhs := ab1 *p ab1 *p W *p (u +p v -p W) -p apb *p apb *p u *p v
  let sq := a2m1 *p b2m1 *p (a *p l1 -p b *p l2) *p (a *p l1 -p b *p l2)
  lhs -p sq

private def tri2RemExpr : PExpr :=
  let x := PExpr.var 0; let y := PExpr.var 1
  let l0 := PExpr.var 2; let l1 := PExpr.var 3; let l2 := PExpr.var 4
  let a := PExpr.const 1 +p x; let b := PExpr.const 1 +p y
  let W := l0 +p l1 +p l2
  let a2m1 := a *p a -p PExpr.const 1; let b2m1 := b *p b -p PExpr.const 1
  let u := a *p a *p W -p l2 *p a2m1; let v := b *p b *p W -p l1 *p b2m1
  let ell2 := b *p b *p u +p a *p a *p v -p a *p a *p b *p b *p W
  let ab1 := a *p b +p PExpr.const 1; let apb := a +p b
  let lhs := ab1 *p ab1 *p W *p ell2 -p apb *p apb *p u *p v
  let sq := a2m1 *p b2m1 *p (a *p l1 -p b *p l2) *p (a *p l1 -p b *p l2)
  lhs -p sq

private theorem tri1_rem_nonneg : (normPoly tri1RemExpr).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem tri2_rem_nonneg : (normPoly tri2RemExpr).all (fun tc => isNonnegInt tc.2) = true := rfl

private theorem tri1_ineq {a b l0 l1 l2 : K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) :
    let W := l0 + l1 + l2
    let u := W + l1 * (a * a - 1)
    let v := W + l2 * (b * b - 1)
    (a + b) * (a + b) * u * v ≤ (a * b + 1) * (a * b + 1) * W * (u + v - W) := by
  let x := a - 1; let y := b - 1
  have hx : 0 ≤ x := sub_nonneg_of_le' ha
  have hy : 0 ≤ y := sub_nonneg_of_le' hb
  have hax : 1 + x = a := by
    dsimp only [x]; rw [sub_eq_add_neg, add_comm' a (-1), ← add_assoc', add_neg_cancel', zero_add']
  have hby : 1 + y = b := by
    dsimp only [y]; rw [sub_eq_add_neg, add_comm' b (-1), ← add_assoc', add_neg_cancel', zero_add']
  let env : Nat → K := fun | 0 => x | 1 => y | 2 => l0 | 3 => l1 | 4 => l2 | _ => 0
  have henv : ∀ i, 0 ≤ env i := fun i => by
    match i with | 0 => exact hx | 1 => exact hy | 2 => exact hl0 | 3 => exact hl1 | 4 => exact hl2 | _ + 5 => exact le_refl' 0
  have hrem := poly_nonneg_of_norm env henv tri1RemExpr tri1_rem_nonneg
  have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
  simp only [tri1RemExpr, evalPExpr, env, h1, hax, hby] at hrem
  have ha2 : 0 ≤ a * a - 1 := sub_nonneg_of_le' (by
    have := mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' zero_lt_one') ha) ha
    rw [mul_one'] at this; exact le_trans' ha this)
  have hb2 : 0 ≤ b * b - 1 := sub_nonneg_of_le' (by
    have := mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' zero_lt_one') hb) hb
    rw [mul_one'] at this; exact le_trans' hb this)
  have hsq : 0 ≤ (a * a - 1) * (b * b - 1) * (a * l1 - b * l2) * (a * l1 - b * l2) := by
    rw [mul_assoc' ((a * a - 1) * (b * b - 1))]
    exact mul_nonneg' (mul_nonneg' ha2 hb2) (sq_nonneg' (a * l1 - b * l2))
  apply le_of_sub_nonneg'
  have htot := add_nonneg' hrem hsq
  rw [sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at htot
  exact htot

private theorem tri2_ineq {a b l0 l1 l2 : K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) :
    let W := l0 + l1 + l2
    let u := a * a * W - l2 * (a * a - 1)
    let v := b * b * W - l1 * (b * b - 1)
    (a + b) * (a + b) * u * v ≤ (a * b + 1) * (a * b + 1) * W * (b * b * u + a * a * v - a * a * b * b * W) := by
  let x := a - 1; let y := b - 1
  have hx : 0 ≤ x := sub_nonneg_of_le' ha
  have hy : 0 ≤ y := sub_nonneg_of_le' hb
  have hax : 1 + x = a := by
    dsimp only [x]; rw [sub_eq_add_neg, add_comm' a (-1), ← add_assoc', add_neg_cancel', zero_add']
  have hby : 1 + y = b := by
    dsimp only [y]; rw [sub_eq_add_neg, add_comm' b (-1), ← add_assoc', add_neg_cancel', zero_add']
  let env : Nat → K := fun | 0 => x | 1 => y | 2 => l0 | 3 => l1 | 4 => l2 | _ => 0
  have henv : ∀ i, 0 ≤ env i := fun i => by
    match i with | 0 => exact hx | 1 => exact hy | 2 => exact hl0 | 3 => exact hl1 | 4 => exact hl2 | _ + 5 => exact le_refl' 0
  have hrem := poly_nonneg_of_norm env henv tri2RemExpr tri2_rem_nonneg
  have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
  simp only [tri2RemExpr, evalPExpr, env, h1, hax, hby] at hrem
  have ha2 : 0 ≤ a * a - 1 := sub_nonneg_of_le' (by
    have := mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' zero_lt_one') ha) ha
    rw [mul_one'] at this; exact le_trans' ha this)
  have hb2 : 0 ≤ b * b - 1 := sub_nonneg_of_le' (by
    have := mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' zero_lt_one') hb) hb
    rw [mul_one'] at this; exact le_trans' hb this)
  have hsq : 0 ≤ (a * a - 1) * (b * b - 1) * (a * l1 - b * l2) * (a * l1 - b * l2) := by
    rw [mul_assoc' ((a * a - 1) * (b * b - 1))]
    exact mul_nonneg' (mul_nonneg' ha2 hb2) (sq_nonneg' (a * l1 - b * l2))
  apply le_of_sub_nonneg'
  have htot := add_nonneg' hrem hsq
  rw [sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at htot
  exact htot

/-- **Weighted Reverse-Chebyshev / Sharp Cassels–Kantorovich Inequality (All `m ≥ 1`):**
For any finite nonnegative weights `w` with `∑ w > 0` and any bounded positive
functions `c ∈ [c_min, α² c_min]`, `r ∈ [r_min, β² r_min]` (`α, β ≥ 1`),
`(α + β)² (∑ w c)(∑ w r) ≤ (α β + 1)² (∑ w)(∑ w c r)`. -/
theorem weighted_reverse_chebyshev {m : Nat} (w c r : Fin m → K)
    (c_min r_min α β : K)
    (hc_min : 0 < c_min) (hr_min : 0 < r_min)
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w)
    (hc : ∀ j, c_min ≤ c j ∧ c j ≤ α * α * c_min)
    (hr : ∀ j, r_min ≤ r j ∧ r j ≤ β * β * r_min) :
    (α + β) * (α + β) * finSum (fun j => w j * c j) * finSum (fun j => w j * r j) ≤
      (α * β + 1) * (α * β + 1) * finSum w * finSum (fun j => w j * c j * r j) := by
  -- Handle degenerate α = 1 or β = 1 directly
  rcases (OrderedField.le_iff_lt_or_eq 1 α).mp hα with hα_gt | hα_eq
  · rcases (OrderedField.le_iff_lt_or_eq 1 β).mp hβ with hβ_gt | hβ_eq
    · -- Main case: α > 1 and β > 1. Normalize c' = c / c_min ∈ [1, α²], r' = r / r_min ∈ [1, β²].
      let c' : Fin m → K := fun j => c j / c_min
      let r' : Fin m → K := fun j => r j / r_min
      have hc_ne : c_min ≠ 0 := ne_of_gt' hc_min
      have hr_ne : r_min ≠ 0 := ne_of_gt' hr_min
      have hc' : ∀ j, 1 ≤ c' j ∧ c' j ≤ α * α := fun j => by
        constructor
        · have h := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc_min)) (hc j).1
          rw [mul_inv_cancel' hc_ne] at h; exact h
        · have h := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hc_min)) (hc j).2
          rw [mul_assoc', mul_inv_cancel' hc_ne, mul_one'] at h; exact h
      have hr' : ∀ j, 1 ≤ r' j ∧ r' j ≤ β * β := fun j => by
        constructor
        · have h := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hr_min)) (hr j).1
          rw [mul_inv_cancel' hr_ne] at h; exact h
        · have h := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hr_min)) (hr j).2
          rw [mul_assoc', mul_inv_cancel' hr_ne, mul_one'] at h; exact h
      let W : K := finSum w
      let U : K := finSum (fun j => w j * c' j)
      let V : K := finSum (fun j => w j * r' j)
      let S : K := finSum (fun j => w j * c' j * r' j)
      -- Pointwise lower bounds: c'*r' >= c' + r' - 1 and c'*r' >= β² c' + α² r' - α² β²
      have hS1 : U + V - W ≤ S := by
        have hpt : ∀ j, w j * c' j + w j * r' j - w j ≤ w j * c' j * r' j := fun j => by
          apply le_of_sub_nonneg'
          have hid : w j * c' j * r' j - (w j * c' j + w j * r' j - w j) = w j * ((c' j - 1) * (r' j - 1)) := by
            let e : Nat → K := fun | 0 => w j | 1 => c' j | 2 => r' j | _ => 0
            have h := poly_eq_of_norm e
              (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 -p (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 -p PExpr.var 0))
              (PExpr.var 0 *p ((PExpr.var 1 -p PExpr.const 1) *p (PExpr.var 2 -p PExpr.const 1))) rfl
            have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
            simpa [evalPExpr, e, h1] using h
          rw [hid]
          exact mul_nonneg' (hw j) (mul_nonneg' (sub_nonneg_of_le' (hc' j).1) (sub_nonneg_of_le' (hr' j).1))
        have hsum := finSum_le hpt
        rw [finSum_sub, finSum_add] at hsum; exact hsum
      have hS2 : β * β * U + α * α * V - α * α * (β * β) * W ≤ S := by
        have hpt : ∀ j, β * β * (w j * c' j) + α * α * (w j * r' j) - α * α * (β * β) * w j ≤ w j * c' j * r' j := fun j => by
          apply le_of_sub_nonneg'
          have hid : w j * c' j * r' j - (β * β * (w j * c' j) + α * α * (w j * r' j) - α * α * (β * β) * w j) =
                     w j * ((α * α - c' j) * (β * β - r' j)) := by
            let e : Nat → K := fun | 0 => w j | 1 => c' j | 2 => r' j | 3 => α | 4 => β | _ => 0
            exact poly_eq_of_norm e
              (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2
               -p (PExpr.var 4 *p PExpr.var 4 *p (PExpr.var 0 *p PExpr.var 1)
                   +p PExpr.var 3 *p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 2)
                   -p PExpr.var 3 *p PExpr.var 3 *p (PExpr.var 4 *p PExpr.var 4) *p PExpr.var 0))
              (PExpr.var 0 *p ((PExpr.var 3 *p PExpr.var 3 -p PExpr.var 1) *p (PExpr.var 4 *p PExpr.var 4 -p PExpr.var 2))) rfl
          rw [hid]
          exact mul_nonneg' (hw j) (mul_nonneg' (sub_nonneg_of_le' (hc' j).2) (sub_nonneg_of_le' (hr' j).2))
        have hsum := finSum_le hpt
        rw [finSum_sub, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left] at hsum
        exact hsum
      have ha2_pos : 0 < α * α - 1 := sub_pos_of_lt' (by
        have h1 := mul_lt_mul_of_pos_left' (OrderedField.lt_trans 0 1 α zero_lt_one' hα_gt) hα_gt
        rw [mul_one'] at h1; exact OrderedField.lt_trans 1 α (α * α) hα_gt h1)
      have hb2_pos : 0 < β * β - 1 := sub_pos_of_lt' (by
        have h1 := mul_lt_mul_of_pos_left' (OrderedField.lt_trans 0 1 β zero_lt_one' hβ_gt) hβ_gt
        rw [mul_one'] at h1; exact OrderedField.lt_trans 1 β (β * β) hβ_gt h1)
      have hUW : W ≤ U := by
        have h := finSum_le (fun j => by have := mul_le_mul_of_nonneg_left' (hw j) (hc' j).1; rw [mul_one'] at this; exact this)
        exact h
      have hU_ub : U ≤ α * α * W := by
        have h := finSum_le (fun j => by
          have := mul_le_mul_of_nonneg_left' (hw j) (hc' j).2
          rw [mul_comm' (w j) (α * α)] at this; exact this)
        rw [finSum_mul_left] at h; exact h
      have hVW : W ≤ V := by
        have h := finSum_le (fun j => by have := mul_le_mul_of_nonneg_left' (hw j) (hr' j).1; rw [mul_one'] at this; exact this)
        exact h
      have hV_ub : V ≤ β * β * W := by
        have h := finSum_le (fun j => by
          have := mul_le_mul_of_nonneg_left' (hw j) (hr' j).2
          rw [mul_comm' (w j) (β * β)] at this; exact this)
        rw [finSum_mul_left] at h; exact h
      -- Prove normalized inequality: (α+β)² U V ≤ (αβ+1)² W S
      have hnorm : (α + β) * (α + β) * U * V ≤ (α * β + 1) * (α * β + 1) * W * S := by
        have hcoeff_nn : 0 ≤ (α * β + 1) * (α * β + 1) * W :=
          mul_nonneg' (sq_nonneg' (α * β + 1)) (le_of_lt' hw_pos)
        rcases OrderedField.lt_trichotomy ((U - W) / (α * α - 1) + (V - W) / (β * β - 1)) W with hlt | heq | hgt
        · -- Triangle 1: l1 + l2 ≤ W
          let l1 := (U - W) / (α * α - 1)
          let l2 := (V - W) / (β * β - 1)
          let l0 := W - (l1 + l2)
          have hl1 : 0 ≤ l1 := div_nonneg' (sub_nonneg_of_le' hUW) ha2_pos
          have hl2 : 0 ≤ l2 := div_nonneg' (sub_nonneg_of_le' hVW) hb2_pos
          have hl0 : 0 ≤ l0 := sub_nonneg_of_le' (le_of_lt' hlt)
          have hW_eq : l0 + l1 + l2 = W := by
            dsimp only [l0]; rw [add_assoc', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
          have hU_eq : (l0 + l1 + l2) + l1 * (α * α - 1) = U := by
            rw [hW_eq]; dsimp only [l1]; rw [div_mul_cancel' _ (ne_of_gt' ha2_pos), sub_eq_add_neg, add_comm' U, ← add_assoc', add_neg_cancel', zero_add']
          have hV_eq : (l0 + l1 + l2) + l2 * (β * β - 1) = V := by
            rw [hW_eq]; dsimp only [l2]; rw [div_mul_cancel' _ (ne_of_gt' hb2_pos), sub_eq_add_neg, add_comm' V, ← add_assoc', add_neg_cancel', zero_add']
          have ht := tri1_ineq hα hβ hl0 hl1 hl2
          dsimp only at ht
          rw [hU_eq, hV_eq, hW_eq] at ht
          exact le_trans' ht (mul_le_mul_of_nonneg_left' hcoeff_nn hS1)
        · -- Boundary of Triangle 1 (l0 = 0)
          let l1 := (U - W) / (α * α - 1)
          let l2 := (V - W) / (β * β - 1)
          have hl1 : 0 ≤ l1 := div_nonneg' (sub_nonneg_of_le' hUW) ha2_pos
          have hl2 : 0 ≤ l2 := div_nonneg' (sub_nonneg_of_le' hVW) hb2_pos
          have hW_eq : 0 + l1 + l2 = W := by rw [zero_add']; exact heq
          have hU_eq : (0 + l1 + l2) + l1 * (α * α - 1) = U := by
            rw [hW_eq]; dsimp only [l1]; rw [div_mul_cancel' _ (ne_of_gt' ha2_pos), sub_eq_add_neg, add_comm' U, ← add_assoc', add_neg_cancel', zero_add']
          have hV_eq : (0 + l1 + l2) + l2 * (β * β - 1) = V := by
            rw [hW_eq]; dsimp only [l2]; rw [div_mul_cancel' _ (ne_of_gt' hb2_pos), sub_eq_add_neg, add_comm' V, ← add_assoc', add_neg_cancel', zero_add']
          have ht := tri1_ineq hα hβ (le_refl' 0) hl1 hl2
          dsimp only at ht
          rw [hU_eq, hV_eq, hW_eq] at ht
          exact le_trans' ht (mul_le_mul_of_nonneg_left' hcoeff_nn hS1)
        · -- Triangle 2: (α² W - U)/(α² - 1) + (β² W - V)/(β² - 1) < W
          let l2 := (α * α * W - U) / (α * α - 1)
          let l1 := (β * β * W - V) / (β * β - 1)
          let l0 := W - (l1 + l2)
          have hl2 : 0 ≤ l2 := div_nonneg' (sub_nonneg_of_le' hU_ub) ha2_pos
          have hl1 : 0 ≤ l1 := div_nonneg' (sub_nonneg_of_le' hV_ub) hb2_pos
          have hl0 : 0 ≤ l0 := by
            have h12 : l1 + l2 < W := by
              have hA : l2 + (U - W) / (α * α - 1) = W := by
                dsimp only [l2]
                apply mul_left_cancel' (a := α * α - 1) (ne_of_gt' ha2_pos)
                rw [left_distrib', mul_div_cancel' _ (ne_of_gt' ha2_pos), mul_div_cancel' _ (ne_of_gt' ha2_pos)]
                let e : Nat → K := fun | 0 => α | 1 => W | 2 => U | _ => 0
                have h := poly_eq_of_norm e
                  ((PExpr.var 0 *p PExpr.var 0 *p PExpr.var 1 -p PExpr.var 2) +p (PExpr.var 2 -p PExpr.var 1))
                  ((PExpr.var 0 *p PExpr.var 0 -p PExpr.const 1) *p PExpr.var 1) rfl
                have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
                simpa [evalPExpr, e, h1'] using h
              have hB : l1 + (V - W) / (β * β - 1) = W := by
                dsimp only [l1]
                apply mul_left_cancel' (a := β * β - 1) (ne_of_gt' hb2_pos)
                rw [left_distrib', mul_div_cancel' _ (ne_of_gt' hb2_pos), mul_div_cancel' _ (ne_of_gt' hb2_pos)]
                let e : Nat → K := fun | 0 => β | 1 => W | 2 => V | _ => 0
                have h := poly_eq_of_norm e
                  ((PExpr.var 0 *p PExpr.var 0 *p PExpr.var 1 -p PExpr.var 2) +p (PExpr.var 2 -p PExpr.var 1))
                  ((PExpr.var 0 *p PExpr.var 0 -p PExpr.const 1) *p PExpr.var 1) rfl
                have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
                simpa [evalPExpr, e, h1'] using h
              have htot : (l1 + l2) + ((U - W) / (α * α - 1) + (V - W) / (β * β - 1)) = W + W := by
                calc (l1 + l2) + ((U - W) / (α * α - 1) + (V - W) / (β * β - 1))
                    = (l2 + (U - W) / (α * α - 1)) + (l1 + (V - W) / (β * β - 1)) := by
                      let e : Nat → K := fun | 0 => l1 | 1 => l2 | 2 => (U - W) / (α * α - 1) | 3 => (V - W) / (β * β - 1) | _ => 0
                      exact poly_eq_of_norm e ((PExpr.var 0 +p PExpr.var 1) +p (PExpr.var 2 +p PExpr.var 3))
                        ((PExpr.var 1 +p PExpr.var 2) +p (PExpr.var 0 +p PExpr.var 3)) rfl
                  _ = W + W := by rw [hA, hB]
              have hcmp : (l1 + l2) + W < (l1 + l2) + ((U - W) / (α * α - 1) + (V - W) / (β * β - 1)) :=
                OrderedField.add_lt_add_left _ _ (l1 + l2) hgt
              rw [htot] at hcmp
              have hcancel := add_lt_add_right' (-W) hcmp
              rw [add_assoc', add_neg_cancel', add_zero', add_assoc', add_neg_cancel', add_zero'] at hcancel
              exact hcancel
            exact sub_nonneg_of_le' (le_of_lt' h12)
          have hW_eq : l0 + l1 + l2 = W := by
            dsimp only [l0]; rw [add_assoc', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
          have hU_eq : α * α * (l0 + l1 + l2) - l2 * (α * α - 1) = U := by
            rw [hW_eq]; dsimp only [l2]; rw [div_mul_cancel' _ (ne_of_gt' ha2_pos)]
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
          have hV_eq : β * β * (l0 + l1 + l2) - l1 * (β * β - 1) = V := by
            rw [hW_eq]; dsimp only [l1]; rw [div_mul_cancel' _ (ne_of_gt' hb2_pos)]
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
          have ht := tri2_ineq hα hβ hl0 hl1 hl2
          dsimp only at ht
          rw [hU_eq, hV_eq, hW_eq] at ht
          have hS2' : β * β * U + α * α * V - α * α * β * β * W ≤ S := by
            rw [← mul_assoc' (α * α) β β] at hS2; exact hS2
          exact le_trans' ht (mul_le_mul_of_nonneg_left' hcoeff_nn hS2')
      -- Rescale back by c_min * r_min > 0
      have hscale := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hc_min hr_min)) hnorm
      have hU_sc : U * c_min = finSum (fun j => w j * c j) := by
        dsimp only [U, c']; rw [← finSum_mul_right]
        congr 1; funext j; rw [mul_assoc', div_mul_cancel' _ hc_ne]
      have hV_sc : V * r_min = finSum (fun j => w j * r j) := by
        dsimp only [V, r']; rw [← finSum_mul_right]
        congr 1; funext j; rw [mul_assoc', div_mul_cancel' _ hr_ne]
      have hS_sc : S * (c_min * r_min) = finSum (fun j => w j * c j * r j) := by
        dsimp only [S, c', r']; rw [← finSum_mul_right]
        congr 1; funext j
        calc w j * (c j / c_min) * (r j / r_min) * (c_min * r_min)
            = w j * ((c j / c_min) * c_min) * ((r j / r_min) * r_min) := by
              let e : Nat → K := fun | 0 => w j | 1 => c j / c_min | 2 => r j / r_min | 3 => c_min | 4 => r_min | _ => 0
              exact poly_eq_of_norm e
                (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 3 *p PExpr.var 4))
                (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 3) *p (PExpr.var 2 *p PExpr.var 4)) rfl
          _ = w j * c j * r j := by rw [div_mul_cancel' _ hc_ne, div_mul_cancel' _ hr_ne]
      have hL_sc : (α + β) * (α + β) * U * V * (c_min * r_min) =
                   (α + β) * (α + β) * (U * c_min) * (V * r_min) := by
        let e : Nat → K := fun | 0 => (α + β) * (α + β) | 1 => U | 2 => V | 3 => c_min | 4 => r_min | _ => 0
        exact poly_eq_of_norm e
          (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 3 *p PExpr.var 4))
          (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 3) *p (PExpr.var 2 *p PExpr.var 4)) rfl
      have hR_sc : (α * β + 1) * (α * β + 1) * W * S * (c_min * r_min) =
                   (α * β + 1) * (α * β + 1) * W * (S * (c_min * r_min)) := by rw [mul_assoc']
      rw [hL_sc, hU_sc, hV_sc, hR_sc, hS_sc] at hscale
      exact hscale
    · -- Degenerate case β = 1: r j = r_min for all j
      subst hβ_eq
      have hr_const : ∀ j, r j = r_min := fun j => by
        have h1 := (hr j).1; have h2 := (hr j).2; rw [one_mul', one_mul'] at h2
        rcases (OrderedField.le_iff_lt_or_eq r_min (r j)).mp h1 with hlt | heq
        · rcases (OrderedField.le_iff_lt_or_eq (r j) r_min).mp h2 with hlt2 | heq2
          · exact False.elim (lt_asymm' hlt hlt2)
          · exact heq2
        · exact heq.symm
      have hr_sum : finSum (fun j => w j * r j) = finSum w * r_min := by
        have h : (fun j => w j * r j) = (fun j => w j * r_min) := funext fun j => by rw [hr_const j]
        rw [h, finSum_mul_right]
      have hcr_sum : finSum (fun j => w j * c j * r j) = finSum (fun j => w j * c j) * r_min := by
        have h : (fun j => w j * c j * r j) = (fun j => w j * c j * r_min) := funext fun j => by rw [hr_const j]
        rw [h, finSum_mul_right]
      rw [hr_sum, hcr_sum, mul_one']
      have heq_both : (α + 1) * (α + 1) * finSum (fun j => w j * c j) * (finSum w * r_min) =
                      (α + 1) * (α + 1) * finSum w * (finSum (fun j => w j * c j) * r_min) := by
        let e : Nat → K := fun | 0 => (α + 1) * (α + 1) | 1 => finSum (fun j => w j * c j) | 2 => finSum w | 3 => r_min | _ => 0
        exact poly_eq_of_norm e
          (PExpr.var 0 *p PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 3))
          (PExpr.var 0 *p PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 3)) rfl
      rw [heq_both]; exact le_refl' _
  · -- Degenerate case α = 1: c j = c_min for all j
    subst hα_eq
    have hc_const : ∀ j, c j = c_min := fun j => by
      have h1 := (hc j).1; have h2 := (hc j).2; rw [one_mul', one_mul'] at h2
      rcases (OrderedField.le_iff_lt_or_eq c_min (c j)).mp h1 with hlt | heq
      · rcases (OrderedField.le_iff_lt_or_eq (c j) c_min).mp h2 with hlt2 | heq2
        · exact False.elim (lt_asymm' hlt hlt2)
        · exact heq2
      · exact heq.symm
    have hc_sum : finSum (fun j => w j * c j) = finSum w * c_min := by
      have h : (fun j => w j * c j) = (fun j => w j * c_min) := funext fun j => by rw [hc_const j]
      rw [h, finSum_mul_right]
    have hcr_sum : finSum (fun j => w j * c j * r j) = c_min * finSum (fun j => w j * r j) := by
      have h : (fun j => w j * c j * r j) = (fun j => c_min * (w j * r j)) := funext fun j => by
        rw [hc_const j, mul_comm' (w j) c_min, mul_assoc']
      rw [h, finSum_mul_left]
    rw [hc_sum, hcr_sum, one_mul', add_comm' 1 β]
    have heq_both : (β + 1) * (β + 1) * (finSum w * c_min) * finSum (fun j => w j * r j) =
                    (β + 1) * (β + 1) * finSum w * (c_min * finSum (fun j => w j * r j)) := by
      let e : Nat → K := fun | 0 => (β + 1) * (β + 1) | 1 => finSum w | 2 => c_min | 3 => finSum (fun j => w j * r j) | _ => 0
      exact poly_eq_of_norm e
        (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2) *p PExpr.var 3)
        (PExpr.var 0 *p PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 3)) rfl
    rw [heq_both]; exact le_refl' _

/-! ## Section 3: Theorem 1 — Sharp Non-Parametric Collider-Stratification Survival Paradox Theory -/

structure ColliderModel (K : Type u) [OrderedField K] (m : Nat) where
  pi : Fin m → K
  s0 : Fin m → K
  s1 : Fin m → K
  r0 : Fin m → K
  r1 : Fin m → K
  hpi : ∀ j, 0 ≤ pi j
  hpi_pos : 0 < finSum pi
  hs0 : ∀ j, 0 < s0 j
  hs1 : ∀ j, 0 < s1 j
  hr0 : ∀ j, 0 < r0 j
  hr1 : ∀ j, 0 < r1 j

namespace ColliderModel

def obsRisk0 {m : Nat} (M : ColliderModel K m) : K :=
  finSum (fun j => M.pi j * M.s0 j * M.r0 j) / finSum (fun j => M.pi j * M.s0 j)

def obsRisk1 {m : Nat} (M : ColliderModel K m) : K :=
  finSum (fun j => M.pi j * M.s1 j * M.r1 j) / finSum (fun j => M.pi j * M.s1 j)

def obsRR {m : Nat} (M : ColliderModel K m) : K := M.obsRisk1 / M.obsRisk0

theorem denom0_pos {m : Nat} (M : ColliderModel K m) : 0 < finSum (fun j => M.pi j * M.s0 j) :=
  finSum_pos_of_pos_weights M.hpi M.hpi_pos M.hs0

theorem denom1_pos {m : Nat} (M : ColliderModel K m) : 0 < finSum (fun j => M.pi j * M.s1 j) :=
  finSum_pos_of_pos_weights M.hpi M.hpi_pos M.hs1

theorem num0_pos {m : Nat} (M : ColliderModel K m) : 0 < finSum (fun j => M.pi j * M.s0 j * M.r0 j) := by
  have h : (fun j => M.pi j * M.s0 j * M.r0 j) = (fun j => M.pi j * (M.s0 j * M.r0 j)) :=
    funext fun j => mul_assoc' _ _ _
  rw [h]; exact finSum_pos_of_pos_weights M.hpi M.hpi_pos (fun j => mul_pos' (M.hs0 j) (M.hr0 j))

theorem num1_pos {m : Nat} (M : ColliderModel K m) : 0 < finSum (fun j => M.pi j * M.s1 j * M.r1 j) := by
  have h : (fun j => M.pi j * M.s1 j * M.r1 j) = (fun j => M.pi j * (M.s1 j * M.r1 j)) :=
    funext fun j => mul_assoc' _ _ _
  rw [h]; exact finSum_pos_of_pos_weights M.hpi M.hpi_pos (fun j => mul_pos' (M.hs1 j) (M.hr1 j))

theorem obsRisk0_pos {m : Nat} (M : ColliderModel K m) : 0 < M.obsRisk0 := div_pos' M.num0_pos M.denom0_pos
theorem obsRisk1_pos {m : Nat} (M : ColliderModel K m) : 0 < M.obsRisk1 := div_pos' M.num1_pos M.denom1_pos
theorem obsRR_pos {m : Nat} (M : ColliderModel K m) : 0 < M.obsRR := div_pos' M.obsRisk1_pos M.obsRisk0_pos

/-- **Theorem 1 (Sharp Non-Parametric Bound for Pure Collider-Stratification Survival Paradoxes):**
For any `m`-stratum population with `A ⊥ U`, true conditional causal risk ratio at least `ρ > 0`,
selection-interaction span `κ_S ≤ α²`, and mortality span `Γ_Y ≤ β²` (`α, β ≥ 1`):
`((α + β) / (α * β + 1))² ≤ obsRR / ρ`. -/
theorem collider_paradox_sharp_bound {m : Nat} (M : ColliderModel K m)
    (ρ c_min r_min α β : K)
    (hρ : 0 < ρ) (hc_min : 0 < c_min) (hr_min : 0 < r_min)
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h_causal : ∀ j, ρ * M.r0 j ≤ M.r1 j)
    (h_sel : ∀ j, c_min ≤ M.s1 j / M.s0 j ∧ M.s1 j / M.s0 j ≤ α * α * c_min)
    (h_mort : ∀ j, r_min ≤ M.r0 j ∧ M.r0 j ≤ β * β * r_min) :
    ((α + β) / (α * β + 1)) * ((α + β) / (α * β + 1)) ≤ M.obsRR / ρ := by
  let w : Fin m → K := fun j => M.pi j * M.s0 j
  let c : Fin m → K := fun j => M.s1 j / M.s0 j
  have hw : ∀ j, 0 ≤ w j := fun j => mul_nonneg' (M.hpi j) (le_of_lt' (M.hs0 j))
  have hw_pos : 0 < finSum w := M.denom0_pos
  have hrc := weighted_reverse_chebyshev w c M.r0 c_min r_min α β hc_min hr_min hα hβ hw hw_pos h_sel h_mort
  have hwc : finSum (fun j => w j * c j) = finSum (fun j => M.pi j * M.s1 j) := by
    congr 1; funext j; dsimp only [w, c]; rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' (M.hs0 j))]
  have hwcr : finSum (fun j => w j * c j * M.r0 j) = finSum (fun j => M.pi j * M.s1 j * M.r0 j) := by
    congr 1; funext j; dsimp only [w, c]; rw [mul_assoc' (M.pi j), mul_div_cancel' _ (ne_of_gt' (M.hs0 j))]
  rw [hwc, hwcr] at hrc
  have h_causal_sum : ρ * finSum (fun j => M.pi j * M.s1 j * M.r0 j) ≤ finSum (fun j => M.pi j * M.s1 j * M.r1 j) := by
    rw [← finSum_mul_left]
    apply finSum_le; intro j
    rw [mul_comm' ρ, mul_assoc', mul_comm' (M.r0 j) ρ]
    exact mul_le_mul_of_nonneg_left' (mul_nonneg' (M.hpi j) (le_of_lt' (M.hs1 j))) (h_causal j)
  have hab1_pos : 0 < α * β + 1 := add_pos' (mul_pos' (lt_of_lt_of_le' zero_lt_one' hα) (lt_of_lt_of_le' zero_lt_one' hβ)) zero_lt_one'
  have hobs_eq : M.obsRR / ρ =
      (finSum (fun j => M.pi j * M.s1 j * M.r1 j) * finSum (fun j => M.pi j * M.s0 j)) /
      (ρ * (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j))) := by
    unfold obsRR obsRisk1 obsRisk0
    rw [div_div_div' (ne_of_gt' M.denom1_pos) (ne_of_gt' M.num0_pos) (ne_of_gt' M.denom0_pos)]
    change (_ * OrderedField.inv _) * OrderedField.inv ρ = _ * OrderedField.inv (ρ * _)
    have hinv : OrderedField.inv (ρ * (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j))) =
                OrderedField.inv (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)) * OrderedField.inv ρ := by
      have hne1 := ne_of_gt' M.denom1_pos; have hne2 := ne_of_gt' M.num0_pos; have hneρ := ne_of_gt' hρ
      have hne12 := ne_of_gt' (mul_pos' M.denom1_pos M.num0_pos)
      apply mul_left_cancel' (a := ρ * (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)))
        (ne_of_gt' (mul_pos' hρ (mul_pos' M.denom1_pos M.num0_pos)))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hρ (mul_pos' M.denom1_pos M.num0_pos)))]
      calc (1 : K) = (ρ * OrderedField.inv ρ) * ((finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)) *
            OrderedField.inv (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j))) := by
            rw [mul_inv_cancel' hneρ, mul_inv_cancel' hne12, one_mul']
        _ = _ := by
            let e : Nat → K := fun
              | 0 => ρ | 1 => OrderedField.inv ρ
              | 2 => finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)
              | 3 => OrderedField.inv (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)) | _ => 0
            exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3))
              ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 3 *p PExpr.var 1)) rfl
    rw [hinv, mul_assoc']
  have hlhs_eq : ((α + β) / (α * β + 1)) * ((α + β) / (α * β + 1)) =
      ((α + β) * (α + β)) / ((α * β + 1) * (α * β + 1)) := by
    change ((α + β) * OrderedField.inv (α * β + 1)) * ((α + β) * OrderedField.inv (α * β + 1)) =
           ((α + β) * (α + β)) * OrderedField.inv ((α * β + 1) * (α * β + 1))
    have hinv : OrderedField.inv ((α * β + 1) * (α * β + 1)) = OrderedField.inv (α * β + 1) * OrderedField.inv (α * β + 1) := by
      apply mul_left_cancel' (a := (α * β + 1) * (α * β + 1)) (ne_of_gt' (mul_pos' hab1_pos hab1_pos))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hab1_pos hab1_pos))]
      calc (1 : K) = ((α * β + 1) * OrderedField.inv (α * β + 1)) * ((α * β + 1) * OrderedField.inv (α * β + 1)) := by
            rw [mul_inv_cancel' (ne_of_gt' hab1_pos), one_mul']
        _ = _ := by
            let e : Nat → K := fun | 0 => α * β + 1 | 1 => OrderedField.inv (α * β + 1) | _ => 0
            exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1))
              ((PExpr.var 0 *p PExpr.var 0) *p (PExpr.var 1 *p PExpr.var 1)) rfl
    rw [hinv]
    let e : Nat → K := fun | 0 => α + β | 1 => OrderedField.inv (α * β + 1) | _ => 0
    exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1))
      ((PExpr.var 0 *p PExpr.var 0) *p (PExpr.var 1 *p PExpr.var 1)) rfl
  rw [hlhs_eq, hobs_eq]
  rw [div_le_div_iff' (mul_pos' hab1_pos hab1_pos) (mul_pos' hρ (mul_pos' M.denom1_pos M.num0_pos))]
  have hstep1 := mul_le_mul_of_nonneg_left' (le_of_lt' hρ) hrc
  have hstep2 := mul_le_mul_of_nonneg_left' (mul_nonneg' (sq_nonneg' (α * β + 1)) (le_of_lt' M.denom0_pos)) h_causal_sum
  have hmid : ρ * ((α * β + 1) * (α * β + 1) * finSum (fun j => M.pi j * M.s0 j) * finSum (fun j => M.pi j * M.s1 j * M.r0 j)) =
              (α * β + 1) * (α * β + 1) * finSum (fun j => M.pi j * M.s0 j) * (ρ * finSum (fun j => M.pi j * M.s1 j * M.r0 j)) := by
    let e : Nat → K := fun
      | 0 => ρ | 1 => (α * β + 1) * (α * β + 1) | 2 => finSum (fun j => M.pi j * M.s0 j)
      | 3 => finSum (fun j => M.pi j * M.s1 j * M.r0 j) | _ => 0
    exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3))
      (PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 0 *p PExpr.var 3)) rfl
  have hL_eq : (α + β) * (α + β) * (ρ * (finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j))) =
               ρ * ((α + β) * (α + β) * finSum (fun j => M.pi j * M.s1 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)) := by
    let e : Nat → K := fun
      | 0 => (α + β) * (α + β) | 1 => ρ | 2 => finSum (fun j => M.pi j * M.s1 j)
      | 3 => finSum (fun j => M.pi j * M.s0 j * M.r0 j) | _ => 0
    exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 3)))
      (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 3)) rfl
  have hR_eq : finSum (fun j => M.pi j * M.s1 j * M.r1 j) * finSum (fun j => M.pi j * M.s0 j) * ((α * β + 1) * (α * β + 1)) =
               (α * β + 1) * (α * β + 1) * finSum (fun j => M.pi j * M.s0 j) * finSum (fun j => M.pi j * M.s1 j * M.r1 j) := by
    let e : Nat → K := fun
      | 0 => finSum (fun j => M.pi j * M.s1 j * M.r1 j) | 1 => finSum (fun j => M.pi j * M.s0 j)
      | 2 => (α * β + 1) * (α * β + 1) | _ => 0
    exact poly_eq_of_norm e (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2)
      (PExpr.var 2 *p PExpr.var 1 *p PExpr.var 0) rfl
  rw [hL_eq, hR_eq]
  exact le_trans' hstep1 (by rw [hmid]; exact hstep2)

/-- **Corollary 1a (Exact Zero Collider Bias under Multiplicative Selection):**
If `s1 j / s0 j = c_const` is constant across latent strata (`α = 1`), then `obsRR ≥ ρ`
unconditionally — no collider-stratification survival paradox can ever occur. -/
theorem multiplicative_selection_zero_bias {m : Nat} (M : ColliderModel K m)
    (ρ c_const : K) (_hρ : 0 < ρ) (hc : 0 < c_const)
    (h_causal : ∀ j, ρ * M.r0 j ≤ M.r1 j)
    (h_mult : ∀ j, M.s1 j = c_const * M.s0 j) :
    ρ ≤ M.obsRR := by
  have hnum : ρ * finSum (fun j => M.pi j * M.s0 j * M.r0 j) * c_const ≤ finSum (fun j => M.pi j * M.s1 j * M.r1 j) := by
    rw [mul_comm' (ρ * _), ← finSum_mul_left, ← finSum_mul_left]
    apply finSum_le; intro j; rw [h_mult j]
    have hL : c_const * (ρ * (M.pi j * M.s0 j * M.r0 j)) = (M.pi j * (c_const * M.s0 j)) * (ρ * M.r0 j) := by
      let e : Nat → K := fun | 0 => c_const | 1 => ρ | 2 => M.pi j | 3 => M.s0 j | 4 => M.r0 j | _ => 0
      exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 3 *p PExpr.var 4)))
        ((PExpr.var 2 *p (PExpr.var 0 *p PExpr.var 3)) *p (PExpr.var 1 *p PExpr.var 4)) rfl
    rw [hL]
    exact mul_le_mul_of_nonneg_left' (mul_nonneg' (M.hpi j) (le_of_lt' (mul_pos' hc (M.hs0 j)))) (h_causal j)
  have hden : finSum (fun j => M.pi j * M.s1 j) = c_const * finSum (fun j => M.pi j * M.s0 j) := by
    rw [← finSum_mul_left]; congr 1; funext j; rw [h_mult j, ← mul_assoc', mul_comm' (M.pi j) c_const, mul_assoc']
  unfold obsRR obsRisk1 obsRisk0
  rw [div_div_div' (ne_of_gt' M.denom1_pos) (ne_of_gt' M.num0_pos) (ne_of_gt' M.denom0_pos)]
  have hρ1 : ρ = ρ / 1 := by
    change ρ = ρ * OrderedField.inv 1
    have hinv1 : OrderedField.inv (1 : K) = 1 := by
      have h := mul_inv_cancel' (a := (1 : K)) (ne_of_gt' zero_lt_one'); rw [one_mul'] at h; exact h
    rw [hinv1, mul_one']
  rw [hρ1, div_le_div_iff' zero_lt_one' (mul_pos' M.denom1_pos M.num0_pos), hden, mul_one']
  have hrew : ρ * (c_const * finSum (fun j => M.pi j * M.s0 j) * finSum (fun j => M.pi j * M.s0 j * M.r0 j)) =
              (ρ * finSum (fun j => M.pi j * M.s0 j * M.r0 j) * c_const) * finSum (fun j => M.pi j * M.s0 j) := by
    let e : Nat → K := fun
      | 0 => ρ | 1 => c_const | 2 => finSum (fun j => M.pi j * M.s0 j) | 3 => finSum (fun j => M.pi j * M.s0 j * M.r0 j) | _ => 0
    exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3))
      (PExpr.var 0 *p PExpr.var 3 *p PExpr.var 1 *p PExpr.var 2) rfl
  rw [hrew]
  exact mul_le_mul_of_nonneg_right' (le_of_lt' M.denom0_pos) hnum

/-- **Corollary 1b (Strict Improvement over Ding–VanderWeele / Smith–VanderWeele):**
For all `α > 1, β > 1`, our exact structural bounding factor `((α β + 1) / (α + β))²`
is strictly smaller (sharper) than `α² β² / (α² + β² - 1)`. -/
theorem collider_paradox_strictly_sharper_than_dv (α β : K) (hα : 1 < α) (hβ : 1 < β) :
    ((α * β + 1) * (α * β + 1)) / ((α + β) * (α + β)) <
      (α * α * (β * β)) / (α * α + β * β - 1) := by
  have hα0 : 0 < α := OrderedField.lt_trans 0 1 α zero_lt_one' hα
  have hβ0 : 0 < β := OrderedField.lt_trans 0 1 β zero_lt_one' hβ
  have ha2 : 0 < α * α - 1 := sub_pos_of_lt' (OrderedField.lt_trans 1 α (α * α) hα (by have := mul_lt_mul_of_pos_left' hα0 hα; rw [mul_one'] at this; exact this))
  have hb2 : 0 < β * β - 1 := sub_pos_of_lt' (OrderedField.lt_trans 1 β (β * β) hβ (by have := mul_lt_mul_of_pos_left' hβ0 hβ; rw [mul_one'] at this; exact this))
  have hden2 : 0 < α * α + β * β - 1 := by
    have : α * α + β * β - 1 = (α * α - 1) + β * β := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc' (α * α), add_comm' (β * β), ← add_assoc']
    rw [this]; exact add_pos' ha2 (mul_pos' hβ0 hβ0)
  rw [div_lt_div_iff' (mul_pos' (add_pos' hα0 hβ0) (add_pos' hα0 hβ0)) hden2]
  apply lt_of_sub_pos'
  have hid : α * α * (β * β) * ((α + β) * (α + β)) - (α * β + 1) * (α * β + 1) * (α * α + β * β - 1) =
             (α * α - 1) * (β * β - 1) * ((1 + 1) * α * β + 1) := by
    let e : Nat → K := fun | 0 => α | 1 => β | _ => 0
    have h := poly_eq_of_norm e
      (PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1) *p ((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 +p PExpr.var 1))
       -p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p (PExpr.var 0 *p PExpr.var 0 +p PExpr.var 1 *p PExpr.var 1 -p PExpr.const 1))
      ((PExpr.var 0 *p PExpr.var 0 -p PExpr.const 1) *p (PExpr.var 1 *p PExpr.var 1 -p PExpr.const 1) *p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h
  rw [hid]
  exact mul_pos' (mul_pos' ha2 hb2) (add_pos' (mul_pos' (mul_pos' (add_pos' zero_lt_one' zero_lt_one') hα0) hβ0) zero_lt_one')

/-- **Corollary 1c (Exact Sharp Attainment):**
For every `α ≥ 1, β ≥ 1, ρ > 0`, there is an explicit 2-stratum `ColliderModel K 2`
achieving exact equality `obsRR / ρ = ((α + β) / (α * β + 1))²`. -/
theorem collider_paradox_exact_attainment (α β ρ : K) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hρ : 0 < ρ) :
    ∃ M : ColliderModel K 2,
      (∀ j, ρ * M.r0 j ≤ M.r1 j) ∧
      (∀ j, 1 ≤ M.s1 j / M.s0 j ∧ M.s1 j / M.s0 j ≤ α * α) ∧
      (∀ j, 1 ≤ M.r0 j ∧ M.r0 j ≤ β * β) ∧
      M.obsRR / ρ = ((α + β) * (α + β)) / ((α * β + 1) * (α * β + 1)) := by
  have hα0 : 0 < α := lt_of_lt_of_le' zero_lt_one' hα
  have hβ0 : 0 < β := lt_of_lt_of_le' zero_lt_one' hβ
  have ha2_ge : 1 ≤ α * α := le_trans' hα (by have := mul_le_mul_of_nonneg_left' (le_of_lt' hα0) hα; rw [mul_one'] at this; exact this)
  have hb2_ge : 1 ≤ β * β := le_trans' hβ (by have := mul_le_mul_of_nonneg_left' (le_of_lt' hβ0) hβ; rw [mul_one'] at this; exact this)
  let M : ColliderModel K 2 := {
    pi := fun j => if j.val = 0 then β else α
    s0 := fun _ => 1
    s1 := fun j => if j.val = 0 then α * α else 1
    r0 := fun j => if j.val = 0 then 1 else β * β
    r1 := fun j => if j.val = 0 then ρ else ρ * (β * β)
    hpi := fin2_forall _ (le_of_lt' hβ0) (le_of_lt' hα0)
    hpi_pos := by rw [finSum_two]; exact add_pos' hβ0 hα0
    hs0 := fun _ => zero_lt_one'
    hs1 := fin2_forall _ (mul_pos' hα0 hα0) zero_lt_one'
    hr0 := fin2_forall _ zero_lt_one' (mul_pos' hβ0 hβ0)
    hr1 := fin2_forall _ hρ (mul_pos' hρ (mul_pos' hβ0 hβ0))
  }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · exact fin2_forall _ (by show ρ * 1 ≤ ρ; rw [mul_one']; exact le_refl' ρ) (le_refl' _)
  · exact fin2_forall _
      (by show 1 ≤ (α * α) / 1 ∧ (α * α) / 1 ≤ α * α
          have h1 : (α * α) / 1 = α * α := by rw [← mul_one' ((α * α) / 1), div_mul_cancel' _ (ne_of_gt' zero_lt_one')]
          rw [h1]; exact ⟨ha2_ge, le_refl' _⟩)
      (by show 1 ≤ (1 : K) / 1 ∧ (1 : K) / 1 ≤ α * α
          have h1 : (1 : K) / 1 = 1 := by rw [← mul_one' ((1 : K) / 1), div_mul_cancel' _ (ne_of_gt' zero_lt_one')]
          rw [h1]; exact ⟨le_refl' 1, ha2_ge⟩)
  · exact fin2_forall _ ⟨le_refl' 1, hb2_ge⟩ ⟨hb2_ge, le_refl' _⟩
  · have hden0 : finSum (fun j => M.pi j * M.s0 j) = β + α := by
      rw [finSum_two]; simp only [M, Nat.one_ne_zero, ↓reduceIte, mul_one']
    have hden1 : finSum (fun j => M.pi j * M.s1 j) = α * (α * β + 1) := by
      rw [finSum_two]; simp only [M, Nat.one_ne_zero, ↓reduceIte, mul_one']
      let e : Nat → K := fun | 0 => α | 1 => β | _ => 0
      have h := poly_eq_of_norm e (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 0) +p PExpr.var 0)
        (PExpr.var 0 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    have hnum0 : finSum (fun j => M.pi j * M.s0 j * M.r0 j) = β * (α * β + 1) := by
      rw [finSum_two]; simp only [M, Nat.one_ne_zero, ↓reduceIte, mul_one']
      let e : Nat → K := fun | 0 => α | 1 => β | _ => 0
      have h := poly_eq_of_norm e (PExpr.var 1 +p PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1))
        (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    have hnum1 : finSum (fun j => M.pi j * M.s1 j * M.r1 j) = ρ * α * β * (α + β) := by
      rw [finSum_two]; simp only [M, Nat.one_ne_zero, ↓reduceIte, mul_one']
      let e : Nat → K := fun | 0 => α | 1 => β | 2 => ρ | _ => 0
      exact poly_eq_of_norm e
        (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 0) *p PExpr.var 2 +p PExpr.var 0 *p (PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 1)))
        (PExpr.var 2 *p PExpr.var 0 *p PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1)) rfl
    unfold obsRR obsRisk1 obsRisk0
    rw [div_div_div' (ne_of_gt' M.denom1_pos) (ne_of_gt' M.num0_pos) (ne_of_gt' M.denom0_pos)]
    rw [hnum1, hden0, hden1, hnum0]
    have hab1_pos : 0 < α * β + 1 := add_pos' (mul_pos' hα0 hβ0) zero_lt_one'
    have hne_d1 : α * (α * β + 1) * (β * (α * β + 1)) ≠ 0 :=
      ne_of_gt' (mul_pos' (mul_pos' hα0 hab1_pos) (mul_pos' hβ0 hab1_pos))
    have hne_d2 : (α * β + 1) * (α * β + 1) ≠ 0 := ne_of_gt' (mul_pos' hab1_pos hab1_pos)
    apply mul_left_cancel' (a := ρ * (α * (α * β + 1) * (β * (α * β + 1)))) (ne_of_gt' (mul_pos' hρ (mul_pos' (mul_pos' hα0 hab1_pos) (mul_pos' hβ0 hab1_pos))))
    have hL : ρ * (α * (α * β + 1) * (β * (α * β + 1))) *
              ((ρ * α * β * (α + β) * (β + α)) / (α * (α * β + 1) * (β * (α * β + 1))) / ρ) =
              ρ * α * β * (α + β) * (β + α) := by
      rw [mul_comm' ρ _, mul_assoc', mul_div_cancel' _ (ne_of_gt' hρ), mul_div_cancel' _ hne_d1]
    have hR : ρ * (α * (α * β + 1) * (β * (α * β + 1))) *
              (((α + β) * (α + β)) / ((α * β + 1) * (α * β + 1))) =
              ρ * α * β * ((α + β) * (α + β)) := by
      have hfac : ρ * (α * (α * β + 1) * (β * (α * β + 1))) =
                  (ρ * α * β) * ((α * β + 1) * (α * β + 1)) := by
        let e : Nat → K := fun | 0 => ρ | 1 => α | 2 => β | 3 => α * β + 1 | _ => 0
        exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 3 *p (PExpr.var 2 *p PExpr.var 3)))
          (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 3 *p PExpr.var 3)) rfl
      rw [hfac, mul_assoc', mul_div_cancel' _ hne_d2]
    rw [hL, hR]
    let e : Nat → K := fun | 0 => ρ | 1 => α | 2 => β | _ => 0
    exact poly_eq_of_norm e
      (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 1 +p PExpr.var 2) *p (PExpr.var 2 +p PExpr.var 1))
      (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p ((PExpr.var 1 +p PExpr.var 2) *p (PExpr.var 1 +p PExpr.var 2))) rfl

end ColliderModel

/-! ## Section 4: Theorem 2 — Logistic Three-Factor Contraction Law & Obesity-Paradox Ceiling -/

/-- Exact sharp ceiling on the selection-interaction ratio under any no-interaction logistic
incidence model `s0(x) = x / (1 + x)`, `s1(x) = a² x / (1 + a² x)` for `x ∈ [θ0, b² θ0]`. -/
theorem logistic_selection_interaction_sharp_bound (a b θ0 θ : K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ0 : 0 < θ0) (hθ : 1 ≤ θ ∧ θ ≤ b * b) :
    let c := fun x => (a * a * x / (1 + a * a * x)) / (x / (1 + x))
    c (b * b * θ0) ≤ c (θ * θ0) ∧ c (θ * θ0) ≤ ((a * b + 1) / (a + b)) * ((a * b + 1) / (a + b)) * c (b * b * θ0) := by
  have ha0 : 0 < a := lt_of_lt_of_le' zero_lt_one' ha
  have hb0 : 0 < b := lt_of_lt_of_le' zero_lt_one' hb
  have ha2_ge : 1 ≤ a * a := le_trans' ha (by have := mul_le_mul_of_nonneg_left' (le_of_lt' ha0) ha; rw [mul_one'] at this; exact this)
  have hb2_ge : 1 ≤ b * b := le_trans' hb (by have := mul_le_mul_of_nonneg_left' (le_of_lt' hb0) hb; rw [mul_one'] at this; exact this)
  have hc_simp : ∀ x : K, 0 < x →
      (a * a * x / (1 + a * a * x)) / (x / (1 + x)) = a * a * (1 + x) / (1 + a * a * x) := fun x hx => by
    have h1x : 0 < 1 + x := add_pos' zero_lt_one' hx
    have h1ax : 0 < 1 + a * a * x := add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hx)
    rw [div_div_div' (ne_of_gt' h1ax) (ne_of_gt' hx) (ne_of_gt' h1x)]
    have hnum : a * a * x * (1 + x) = (a * a * (1 + x)) * x := by
      let e : Nat → K := fun | 0 => a * a | 1 => x | 2 => 1 + x | _ => 0
      exact poly_eq_of_norm e (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2) (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 1) rfl
    rw [hnum]
    apply mul_left_cancel' (a := (1 + a * a * x) * x) (ne_of_gt' (mul_pos' h1ax hx))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' h1ax hx))]
    rw [mul_comm' (1 + a * a * x) x, mul_assoc' x, mul_div_cancel' _ (ne_of_gt' h1ax), mul_comm' x]
  have hx1 : 0 < θ * θ0 := mul_pos' (lt_of_lt_of_le' zero_lt_one' hθ.1) hθ0
  have hx2 : 0 < b * b * θ0 := mul_pos' (mul_pos' hb0 hb0) hθ0
  have h1x0 : 0 < 1 + θ0 := add_pos' zero_lt_one' hθ0
  have h1x1 : 0 < 1 + θ * θ0 := add_pos' zero_lt_one' hx1
  have h1x2 : 0 < 1 + b * b * θ0 := add_pos' zero_lt_one' hx2
  have h1ax0 : 0 < 1 + a * a * θ0 := add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hθ0)
  have h1ax1 : 0 < 1 + a * a * (θ * θ0) := add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hx1)
  have h1ax2 : 0 < 1 + a * a * (b * b * θ0) := add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hx2)
  have hdec : ∀ x y : K, 0 < x → x ≤ y →
      a * a * (1 + y) / (1 + a * a * y) ≤ a * a * (1 + x) / (1 + a * a * x) := fun x y hx hxy => by
    have hy : 0 < y := lt_of_lt_of_le' hx hxy
    rw [div_le_div_iff' (add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hy))
                       (add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) hx))]
    apply le_of_sub_nonneg'
    have hid : a * a * (1 + x) * (1 + a * a * y) - a * a * (1 + y) * (1 + a * a * x) =
               a * a * (a * a - 1) * (y - x) := by
      let e : Nat → K := fun | 0 => a * a | 1 => x | 2 => y | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 1) *p (PExpr.const 1 +p PExpr.var 0 *p PExpr.var 2)
         -p PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 0 *p PExpr.var 1))
        (PExpr.var 0 *p (PExpr.var 0 -p PExpr.const 1) *p (PExpr.var 2 -p PExpr.var 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hid]; exact mul_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' ha0) (le_of_lt' ha0)) (sub_nonneg_of_le' ha2_ge)) (sub_nonneg_of_le' hxy)
  dsimp only
  rw [hc_simp (b * b * θ0) hx2, hc_simp (θ * θ0) hx1]
  constructor
  · exact hdec (θ * θ0) (b * b * θ0) hx1 (mul_le_mul_of_nonneg_right' (le_of_lt' hθ0) hθ.2)
  · have hstep1 : a * a * (1 + θ * θ0) / (1 + a * a * (θ * θ0)) ≤ a * a * (1 + θ0) / (1 + a * a * θ0) :=
      hdec θ0 (θ * θ0) hθ0 (by have := mul_le_mul_of_nonneg_right' (le_of_lt' hθ0) hθ.1; rw [one_mul'] at this; exact this)
    apply le_trans' hstep1
    -- Prove a²(1+θ0)/(1+a²θ0) ≤ ((ab+1)/(a+b))² * a²(1+b²θ0)/(1+a²b²θ0)
    have hab_pos : 0 < a + b := add_pos' ha0 hb0
    have hsq_rhs : ((a * b + 1) / (a + b)) * ((a * b + 1) / (a + b)) * (a * a * (1 + b * b * θ0) / (1 + a * a * (b * b * θ0))) =
        ((a * b + 1) * (a * b + 1) * (a * a * (1 + b * b * θ0))) / ((a + b) * (a + b) * (1 + a * a * (b * b * θ0))) := by
      have hne1 := ne_of_gt' hab_pos; have hne2 := ne_of_gt' h1ax2
      apply mul_left_cancel' (a := (a + b) * (a + b) * (1 + a * a * (b * b * θ0)))
        (ne_of_gt' (mul_pos' (mul_pos' hab_pos hab_pos) h1ax2))
      rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' (mul_pos' hab_pos hab_pos) h1ax2))]
      calc (a + b) * (a + b) * (1 + a * a * (b * b * θ0)) *
            (((a * b + 1) / (a + b)) * ((a * b + 1) / (a + b)) * (a * a * (1 + b * b * θ0) / (1 + a * a * (b * b * θ0))))
          = (((a + b) * ((a * b + 1) / (a + b))) * ((a + b) * ((a * b + 1) / (a + b)))) *
            ((1 + a * a * (b * b * θ0)) * (a * a * (1 + b * b * θ0) / (1 + a * a * (b * b * θ0)))) := by
            let e : Nat → K := fun
              | 0 => a + b | 1 => (a * b + 1) / (a + b) | 2 => 1 + a * a * (b * b * θ0)
              | 3 => a * a * (1 + b * b * θ0) / (1 + a * a * (b * b * θ0)) | _ => 0
            exact poly_eq_of_norm e
              (PExpr.var 0 *p PExpr.var 0 *p PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 1 *p PExpr.var 3))
              (((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1)) *p (PExpr.var 2 *p PExpr.var 3)) rfl
        _ = (a * b + 1) * (a * b + 1) * (a * a * (1 + b * b * θ0)) := by
            rw [mul_div_cancel' _ hne1, mul_div_cancel' _ hne2]
    rw [hsq_rhs, div_le_div_iff' h1ax0 (mul_pos' (mul_pos' hab_pos hab_pos) h1ax2)]
    apply le_of_sub_nonneg'
    have hid : (a * b + 1) * (a * b + 1) * (a * a * (1 + b * b * θ0)) * (1 + a * a * θ0) -
               a * a * (1 + θ0) * ((a + b) * (a + b) * (1 + a * a * (b * b * θ0))) =
               a * a * (a * a - 1) * (b * b - 1) * (a * b * θ0 - 1) * (a * b * θ0 - 1) := by
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => θ0 | _ => 0
      have h := poly_eq_of_norm e
        ((PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p
           (PExpr.var 0 *p PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 1 *p PExpr.var 1 *p PExpr.var 2)) *p
           (PExpr.const 1 +p PExpr.var 0 *p PExpr.var 0 *p PExpr.var 2)
         -p PExpr.var 0 *p PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 2) *p
           ((PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 +p PExpr.var 1) *p
            (PExpr.const 1 +p PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1 *p PExpr.var 2))))
        (PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 0 *p PExpr.var 0 -p PExpr.const 1) *p
           (PExpr.var 1 *p PExpr.var 1 -p PExpr.const 1) *p
           (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 -p PExpr.const 1) *p
           (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 -p PExpr.const 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hid, mul_assoc' (a * a * (a * a - 1) * (b * b - 1))]
    exact mul_nonneg' (mul_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' ha0) (le_of_lt' ha0)) (sub_nonneg_of_le' ha2_ge))
      (sub_nonneg_of_le' hb2_ge)) (sq_nonneg' (a * b * θ0 - 1))

/-- **Theorem 2 (Symmetric Three-Factor Logistic Collider Contraction Law, All `m ≥ 1`):**
Under any no-interaction logistic incidence model (`OR_AS = a²`, `OR_US = b²`) and
mortality span `Γ_Y = g²` (`a, b, g ≥ 1`), for EVERY baseline prevalence `θ0 > 0`
and EVERY latent distribution `π`:
`obsRR / ρ ≥ ((a*b + a*g + b*g + 1) / (a*b*g + a + b + g))²`. -/
theorem logistic_three_factor_contraction_law {m : Nat} (M : ColliderModel K m)
    (a b g θ0 ρ r_min : K) (θ : Fin m → K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : 1 ≤ g) (hθ0 : 0 < θ0) (hρ : 0 < ρ) (hr_min : 0 < r_min)
    (hθ : ∀ j, 1 ≤ θ j ∧ θ j ≤ b * b)
    (hs0_log : ∀ j, M.s0 j = (θ j * θ0) / (1 + θ j * θ0))
    (hs1_log : ∀ j, M.s1 j = (a * a * (θ j * θ0)) / (1 + a * a * (θ j * θ0)))
    (h_causal : ∀ j, ρ * M.r0 j ≤ M.r1 j)
    (h_mort : ∀ j, r_min ≤ M.r0 j ∧ M.r0 j ≤ g * g * r_min) :
    ((a * b + a * g + b * g + 1) / (a * b * g + a + b + g)) *
      ((a * b + a * g + b * g + 1) / (a * b * g + a + b + g)) ≤ M.obsRR / ρ := by
  have ha0 : 0 < a := lt_of_lt_of_le' zero_lt_one' ha
  have hb0 : 0 < b := lt_of_lt_of_le' zero_lt_one' hb
  have hg0 : 0 < g := lt_of_lt_of_le' zero_lt_one' hg
  have hab_pos : 0 < a + b := add_pos' ha0 hb0
  let α : K := (a * b + 1) / (a + b)
  have hα : 1 ≤ α := by
    dsimp only [α]
    have hle : (a + b) * 1 ≤ a * b + 1 := by
      rw [mul_one']; apply le_of_sub_nonneg'
      have hid : (a * b + 1) - (a + b) = (a - 1) * (b - 1) := by
        let e : Nat → K := fun | 0 => a | 1 => b | _ => 0
        have h := poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) -p (PExpr.var 0 +p PExpr.var 1))
          ((PExpr.var 0 -p PExpr.const 1) *p (PExpr.var 1 -p PExpr.const 1)) rfl
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        simpa [evalPExpr, e, h1'] using h
      rw [hid]; exact mul_nonneg' (sub_nonneg_of_le' ha) (sub_nonneg_of_le' hb)
    have hdiv := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' hab_pos)) hle
    rw [mul_one', mul_inv_cancel' (ne_of_gt' hab_pos)] at hdiv
    exact hdiv
  let c_min : K := (a * a * (b * b * θ0) / (1 + a * a * (b * b * θ0))) / (b * b * θ0 / (1 + b * b * θ0))
  have hc_min : 0 < c_min := div_pos'
    (div_pos' (mul_pos' (mul_pos' ha0 ha0) (mul_pos' (mul_pos' hb0 hb0) hθ0))
      (add_pos' zero_lt_one' (mul_pos' (mul_pos' ha0 ha0) (mul_pos' (mul_pos' hb0 hb0) hθ0))))
    (div_pos' (mul_pos' (mul_pos' hb0 hb0) hθ0) (add_pos' zero_lt_one' (mul_pos' (mul_pos' hb0 hb0) hθ0)))
  have h_sel : ∀ j, c_min ≤ M.s1 j / M.s0 j ∧ M.s1 j / M.s0 j ≤ α * α * c_min := fun j => by
    rw [hs0_log j, hs1_log j]
    exact logistic_selection_interaction_sharp_bound a b θ0 (θ j) ha hb hθ0 (hθ j)
  have hmain := M.collider_paradox_sharp_bound ρ c_min r_min α g hρ hc_min hr_min hα hg h_causal h_sel h_mort
  have hfrac_eq : (α + g) / (α * g + 1) = (a * b + a * g + b * g + 1) / (a * b * g + a + b + g) := by
    dsimp only [α]
    have hnum_eq : (a * b + 1) / (a + b) + g = (a * b + a * g + b * g + 1) / (a + b) := by
      apply mul_left_cancel' (a := a + b) (ne_of_gt' hab_pos)
      rw [left_distrib', mul_div_cancel' _ (ne_of_gt' hab_pos), mul_div_cancel' _ (ne_of_gt' hab_pos)]
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
      have h := poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) +p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2)
        (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 2 +p PExpr.const 1) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    have hden_eq : (a * b + 1) / (a + b) * g + 1 = (a * b * g + a + b + g) / (a + b) := by
      apply mul_left_cancel' (a := a + b) (ne_of_gt' hab_pos)
      rw [left_distrib', ← mul_assoc', mul_div_cancel' _ (ne_of_gt' hab_pos), mul_div_cancel' _ (ne_of_gt' hab_pos), mul_one']
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
      have h := poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p PExpr.var 2 +p (PExpr.var 0 +p PExpr.var 1))
        (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hnum_eq, hden_eq]
    have hpos_d : 0 < a * b * g + a + b + g := add_pos' (add_pos' (add_pos' (mul_pos' (mul_pos' ha0 hb0) hg0) ha0) hb0) hg0
    rw [div_div_div' (ne_of_gt' hab_pos) (ne_of_gt' hpos_d) (ne_of_gt' hab_pos)]
    apply mul_left_cancel' (a := (a + b) * (a * b * g + a + b + g)) (ne_of_gt' (mul_pos' hab_pos hpos_d))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' hab_pos hpos_d)),
        mul_assoc', mul_div_cancel' _ (ne_of_gt' hpos_d), mul_comm' (a + b)]
  rw [hfrac_eq] at hmain
  exact hmain

/-- **Exact Sharp Attainment for Theorem 2 (Logistic Three-Factor Contraction Law):**
For every `a, b, g ≥ 1` and `ρ > 0`, there is an explicit 2-stratum no-interaction logistic
`ColliderModel K 2` with `θ0 = 1 / (a * b)` achieving exact equality
`obsRR / ρ = ((a*b + a*g + b*g + 1) / (a*b*g + a + b + g))²`. -/
theorem logistic_three_factor_exact_attainment (a b g ρ : K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : 1 ≤ g) (hρ : 0 < ρ) :
    ∃ (M : ColliderModel K 2) (θ0 : K) (θ : Fin 2 → K),
      0 < θ0 ∧
      (∀ j, 1 ≤ θ j ∧ θ j ≤ b * b) ∧
      (∀ j, M.s0 j = (θ j * θ0) / (1 + θ j * θ0)) ∧
      (∀ j, M.s1 j = (a * a * (θ j * θ0)) / (1 + a * a * (θ j * θ0))) ∧
      (∀ j, ρ * M.r0 j ≤ M.r1 j) ∧
      (∀ j, 1 ≤ M.r0 j ∧ M.r0 j ≤ g * g) ∧
      M.obsRR / ρ = ((a * b + a * g + b * g + 1) * (a * b + a * g + b * g + 1)) /
        ((a * b * g + a + b + g) * (a * b * g + a + b + g)) := by
  have ha0 : 0 < a := lt_of_lt_of_le' zero_lt_one' ha
  have hb0 : 0 < b := lt_of_lt_of_le' zero_lt_one' hb
  have hg0 : 0 < g := lt_of_lt_of_le' zero_lt_one' hg
  have hab_pos : 0 < a * b := mul_pos' ha0 hb0
  have hapb_pos : 0 < a + b := add_pos' ha0 hb0
  have hab1_pos : 0 < a * b + 1 := add_pos' hab_pos zero_lt_one'
  have hb2_ge : 1 ≤ b * b := le_trans' hb (by have := mul_le_mul_of_nonneg_left' (le_of_lt' hb0) hb; rw [mul_one'] at this; exact this)
  have hg2_ge : 1 ≤ g * g := le_trans' hg (by have := mul_le_mul_of_nonneg_left' (le_of_lt' hg0) hg; rw [mul_one'] at this; exact this)
  let θ0 : K := 1 / (a * b)
  have hθ0 : 0 < θ0 := div_pos' zero_lt_one' hab_pos
  let θ : Fin 2 → K := fun j => if j.val = 0 then 1 else b * b
  have hs0_0 : (1 * θ0) / (1 + 1 * θ0) = 1 / (a * b + 1) := by
    rw [one_mul']; dsimp only [θ0]
    have h1 : 1 + 1 / (a * b) = (a * b + 1) / (a * b) := by
      apply mul_left_cancel' (a := a * b) (ne_of_gt' hab_pos)
      rw [left_distrib', mul_one', mul_div_cancel' _ (ne_of_gt' hab_pos), mul_div_cancel' _ (ne_of_gt' hab_pos)]
    rw [h1, div_div_div' (ne_of_gt' hab_pos) (ne_of_gt' hab1_pos) (ne_of_gt' hab_pos), one_mul']
    apply mul_left_cancel' (a := a * b * (a * b + 1)) (ne_of_gt' (mul_pos' hab_pos hab1_pos))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' hab_pos hab1_pos)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hab1_pos), mul_one']
  have hs0_1 : (b * b * θ0) / (1 + b * b * θ0) = b / (a + b) := by
    have hbb : b * b * θ0 = b / a := by
      dsimp only [θ0]; apply mul_left_cancel' (a := a * b) (ne_of_gt' hab_pos)
      rw [mul_comm' (a * b) (b * b * _), mul_assoc' (b * b), div_mul_cancel' _ (ne_of_gt' hab_pos), mul_one']
      rw [mul_comm' a b, mul_assoc' b a, mul_div_cancel' _ (ne_of_gt' ha0)]
    have h1 : 1 + b / a = (a + b) / a := by
      apply mul_left_cancel' (a := a) (ne_of_gt' ha0)
      rw [left_distrib', mul_one', mul_div_cancel' _ (ne_of_gt' ha0), mul_div_cancel' _ (ne_of_gt' ha0)]
    rw [hbb, h1, div_div_div' (ne_of_gt' ha0) (ne_of_gt' hapb_pos) (ne_of_gt' ha0)]
    apply mul_left_cancel' (a := a * (a + b)) (ne_of_gt' (mul_pos' ha0 hapb_pos))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' ha0 hapb_pos)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hapb_pos), mul_comm' a b]
  have hs1_0 : (a * a * (1 * θ0)) / (1 + a * a * (1 * θ0)) = a / (a + b) := by
    rw [one_mul']
    have haa : a * a * θ0 = a / b := by
      dsimp only [θ0]; apply mul_left_cancel' (a := a * b) (ne_of_gt' hab_pos)
      rw [mul_comm' (a * b) (a * a * _), mul_assoc' (a * a), div_mul_cancel' _ (ne_of_gt' hab_pos), mul_one']
      rw [mul_assoc' a b, mul_div_cancel' _ (ne_of_gt' hb0)]
    have h1 : 1 + a / b = (a + b) / b := by
      apply mul_left_cancel' (a := b) (ne_of_gt' hb0)
      rw [left_distrib', mul_one', mul_div_cancel' _ (ne_of_gt' hb0), mul_div_cancel' _ (ne_of_gt' hb0), add_comm' b a]
    rw [haa, h1, div_div_div' (ne_of_gt' hb0) (ne_of_gt' hapb_pos) (ne_of_gt' hb0)]
    apply mul_left_cancel' (a := b * (a + b)) (ne_of_gt' (mul_pos' hb0 hapb_pos))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' hb0 hapb_pos)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hapb_pos), mul_comm' b a]
  have hs1_1 : (a * a * (b * b * θ0)) / (1 + a * a * (b * b * θ0)) = (a * b) / (a * b + 1) := by
    have haabb : a * a * (b * b * θ0) = a * b := by
      dsimp only [θ0]; apply mul_left_cancel' (a := a * b) (ne_of_gt' hab_pos)
      rw [mul_comm' (a * b) (a * a * _), mul_assoc' (a * a), mul_assoc' (b * b), div_mul_cancel' _ (ne_of_gt' hab_pos), mul_one']
      let e : Nat → K := fun | 0 => a | 1 => b | _ => 0
      exact poly_eq_of_norm e (PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1))
        ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1)) rfl
    rw [haabb, add_comm' 1 (a * b)]
  let M : ColliderModel K 2 := {
    pi := fun j => if j.val = 0 then g * b * (a + b) * (a * b + 1) else (a * b + 1) * (a + b)
    s0 := fun j => if j.val = 0 then 1 / (a * b + 1) else b / (a + b)
    s1 := fun j => if j.val = 0 then a / (a + b) else (a * b) / (a * b + 1)
    r0 := fun j => if j.val = 0 then 1 else g * g
    r1 := fun j => if j.val = 0 then ρ else ρ * (g * g)
    hpi := fin2_forall _ (le_of_lt' (mul_pos' (mul_pos' (mul_pos' hg0 hb0) hapb_pos) hab1_pos))
                         (le_of_lt' (mul_pos' hab1_pos hapb_pos))
    hpi_pos := by
      rw [finSum_two]
      exact add_pos' (mul_pos' (mul_pos' (mul_pos' hg0 hb0) hapb_pos) hab1_pos) (mul_pos' hab1_pos hapb_pos)
    hs0 := fin2_forall _ (div_pos' zero_lt_one' hab1_pos) (div_pos' hb0 hapb_pos)
    hs1 := fin2_forall _ (div_pos' ha0 hapb_pos) (div_pos' hab_pos hab1_pos)
    hr0 := fin2_forall _ zero_lt_one' (mul_pos' hg0 hg0)
    hr1 := fin2_forall _ hρ (mul_pos' hρ (mul_pos' hg0 hg0))
  }
  refine ⟨M, θ0, θ, hθ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin2_forall _ ⟨le_refl' 1, hb2_ge⟩ ⟨hb2_ge, le_refl' _⟩
  · exact fin2_forall _ hs0_0.symm hs0_1.symm
  · exact fin2_forall _ hs1_0.symm hs1_1.symm
  · exact fin2_forall _ (by show ρ * 1 ≤ ρ; rw [mul_one']; exact le_refl' ρ) (le_refl' _)
  · exact fin2_forall _ ⟨le_refl' 1, hg2_ge⟩ ⟨hg2_ge, le_refl' _⟩
  · have hp0s0 : M.pi ⟨0, by decide⟩ * M.s0 ⟨0, by decide⟩ = g * b * (a + b) := by
      simp only [M, ↓reduceIte]; rw [mul_assoc' (g * b * (a + b)), mul_div_cancel' _ (ne_of_gt' hab1_pos), mul_one']
    have hp1s0 : M.pi ⟨1, by decide⟩ * M.s0 ⟨1, by decide⟩ = (a * b + 1) * b := by
      simp only [M, Nat.one_ne_zero, ↓reduceIte]; rw [mul_assoc', mul_div_cancel' _ (ne_of_gt' hapb_pos)]
    have hp0s1 : M.pi ⟨0, by decide⟩ * M.s1 ⟨0, by decide⟩ = g * b * (a * b + 1) * a := by
      simp only [M, ↓reduceIte]
      have hre : g * b * (a + b) * (a * b + 1) * (a / (a + b)) =
                 g * b * (a * b + 1) * ((a + b) * (a / (a + b))) := by
        let e : Nat → K := fun | 0 => g * b | 1 => a + b | 2 => a * b + 1 | 3 => a / (a + b) | _ => 0
        exact poly_eq_of_norm e (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3)
          (PExpr.var 0 *p PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 3)) rfl
      rw [hre, mul_div_cancel' _ (ne_of_gt' hapb_pos)]
    have hp1s1 : M.pi ⟨1, by decide⟩ * M.s1 ⟨1, by decide⟩ = (a + b) * (a * b) := by
      simp only [M, Nat.one_ne_zero, ↓reduceIte]
      rw [mul_comm' (a * b + 1) (a + b), mul_assoc', mul_div_cancel' _ (ne_of_gt' hab1_pos)]
    have hden0 : finSum (fun j => M.pi j * M.s0 j) = b * (a * b + a * g + b * g + 1) := by
      rw [finSum_two, hp0s0, hp1s0]
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 2 *p PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1) +p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p PExpr.var 1)
        (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 2 +p PExpr.const 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    have hden1 : finSum (fun j => M.pi j * M.s1 j) = a * b * (a * b * g + a + b + g) := by
      rw [finSum_two, hp0s1, hp1s1]
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 2 *p PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p PExpr.var 0 +p (PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1))
        (PExpr.var 0 *p PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    have hnum0 : finSum (fun j => M.pi j * M.s0 j * M.r0 j) = b * g * (a * b * g + a + b + g) := by
      rw [finSum_two, hp0s0, hp1s0]; simp only [M, Nat.one_ne_zero, ↓reduceIte, mul_one']
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 2 *p PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1) +p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 2))
        (PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    have hnum1 : finSum (fun j => M.pi j * M.s1 j * M.r1 j) = ρ * a * b * g * (a * b + a * g + b * g + 1) := by
      rw [finSum_two, hp0s1, hp1s1]; simp only [M, Nat.one_ne_zero, ↓reduceIte]
      let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | 3 => ρ | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 2 *p PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 3
         +p (PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 3 *p (PExpr.var 2 *p PExpr.var 2)))
        (PExpr.var 3 *p PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 2 +p PExpr.const 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    unfold ColliderModel.obsRR ColliderModel.obsRisk1 ColliderModel.obsRisk0
    rw [div_div_div' (ne_of_gt' M.denom1_pos) (ne_of_gt' M.num0_pos) (ne_of_gt' M.denom0_pos)]
    rw [hnum1, hden0, hden1, hnum0]
    let N := a * b * g + a + b + g
    let D := a * b + a * g + b * g + 1
    have hN_pos : 0 < N := add_pos' (add_pos' (add_pos' (mul_pos' hab_pos hg0) ha0) hb0) hg0
    have hne1 : a * b * N * (b * g * N) ≠ 0 :=
      ne_of_gt' (mul_pos' (mul_pos' hab_pos hN_pos) (mul_pos' (mul_pos' hb0 hg0) hN_pos))
    have hne2 : N * N ≠ 0 := ne_of_gt' (mul_pos' hN_pos hN_pos)
    apply mul_left_cancel' (a := ρ * (a * b * N * (b * g * N)))
      (ne_of_gt' (mul_pos' hρ (mul_pos' (mul_pos' hab_pos hN_pos) (mul_pos' (mul_pos' hb0 hg0) hN_pos))))
    have hL : ρ * (a * b * N * (b * g * N)) * ((ρ * a * b * g * D * (b * D)) / (a * b * N * (b * g * N)) / ρ) =
              ρ * a * b * g * D * (b * D) := by
      rw [mul_comm' ρ _, mul_assoc', mul_div_cancel' _ (ne_of_gt' hρ), mul_div_cancel' _ hne1]
    have hR : ρ * (a * b * N * (b * g * N)) * ((D * D) / (N * N)) = ρ * a * b * b * g * (D * D) := by
      have hfac : ρ * (a * b * N * (b * g * N)) = (ρ * a * b * b * g) * (N * N) := by
        let e : Nat → K := fun | 0 => ρ | 1 => a | 2 => b | 3 => g | 4 => N | _ => 0
        exact poly_eq_of_norm e (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 *p PExpr.var 4 *p (PExpr.var 2 *p PExpr.var 3 *p PExpr.var 4)))
          (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p PExpr.var 2 *p PExpr.var 3 *p (PExpr.var 4 *p PExpr.var 4)) rfl
      rw [hfac, mul_assoc', mul_div_cancel' _ hne2]
    change ρ * (a * b * N * (b * g * N)) * ((ρ * a * b * g * D * (b * D)) / (a * b * N * (b * g * N)) / ρ) =
           ρ * (a * b * N * (b * g * N)) * ((D * D) / (N * N))
    rw [hL, hR]
    let e : Nat → K := fun | 0 => ρ | 1 => a | 2 => b | 3 => g | 4 => D | _ => 0
    exact poly_eq_of_norm e
      (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3 *p PExpr.var 4 *p (PExpr.var 2 *p PExpr.var 4))
      (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 *p PExpr.var 2 *p PExpr.var 3 *p (PExpr.var 4 *p PExpr.var 4)) rfl

/-- Exact tanh-product contraction identity for Theorem 2. -/
theorem three_factor_tanh_identity (a b g : K)
    (ha : 0 < a + 1) (hb : 0 < b + 1) (hg : 0 < g + 1)
    (hD : 0 < a * b + a * g + b * g + 1) (hND : 0 < (a * b * g + a + b + g) + (a * b + a * g + b * g + 1)) :
    let N := a * b * g + a + b + g
    let D := a * b + a * g + b * g + 1
    (N / D - 1) / (N / D + 1) = ((a - 1) / (a + 1)) * ((b - 1) / (b + 1)) * ((g - 1) / (g + 1)) := by
  let N := a * b * g + a + b + g
  let D := a * b + a * g + b * g + 1
  have hND_eq : N + D = (a + 1) * (b + 1) * (g + 1) := by
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
    have h := poly_eq_of_norm e
      ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)
       +p (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 2 +p PExpr.const 1))
      ((PExpr.var 0 +p PExpr.const 1) *p (PExpr.var 1 +p PExpr.const 1) *p (PExpr.var 2 +p PExpr.const 1)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1, N, D] using h
  have hNmD_eq : N - D = (a - 1) * (b - 1) * (g - 1) := by
    let e : Nat → K := fun | 0 => a | 1 => b | 2 => g | _ => 0
    have h := poly_eq_of_norm e
      ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)
       -p (PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 2 +p PExpr.const 1))
      ((PExpr.var 0 -p PExpr.const 1) *p (PExpr.var 1 -p PExpr.const 1) *p (PExpr.var 2 -p PExpr.const 1)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1, N, D] using h
  have hL : (N / D - 1) / (N / D + 1) = (N - D) / (N + D) := by
    have h1 : N / D - 1 = (N - D) / D := by
      apply mul_left_cancel' (a := D) (ne_of_gt' hD)
      rw [mul_sub', mul_div_cancel' _ (ne_of_gt' hD), mul_div_cancel' _ (ne_of_gt' hD), mul_one']
    have h2 : N / D + 1 = (N + D) / D := by
      apply mul_left_cancel' (a := D) (ne_of_gt' hD)
      rw [left_distrib', mul_div_cancel' _ (ne_of_gt' hD), mul_div_cancel' _ (ne_of_gt' hD), mul_one']
    rw [h1, h2, div_div_div' (ne_of_gt' hD) (ne_of_gt' hND) (ne_of_gt' hD)]
    apply mul_left_cancel' (a := D * (N + D)) (ne_of_gt' (mul_pos' hD hND))
    rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' hD hND)), mul_assoc', mul_div_cancel' _ (ne_of_gt' hND), mul_comm' D]
  dsimp only; rw [hL, hND_eq, hNmD_eq]
  apply mul_left_cancel' (a := (a + 1) * (b + 1) * (g + 1)) (ne_of_gt' (mul_pos' (mul_pos' ha hb) hg))
  rw [mul_div_cancel' _ (ne_of_gt' (mul_pos' (mul_pos' ha hb) hg))]
  calc (a - 1) * (b - 1) * (g - 1)
      = ((a + 1) * ((a - 1) / (a + 1))) * ((b + 1) * ((b - 1) / (b + 1))) * ((g + 1) * ((g - 1) / (g + 1))) := by
        rw [mul_div_cancel' _ (ne_of_gt' ha), mul_div_cancel' _ (ne_of_gt' hb), mul_div_cancel' _ (ne_of_gt' hg)]
    _ = (a + 1) * (b + 1) * (g + 1) * (((a - 1) / (a + 1)) * ((b - 1) / (b + 1)) * ((g - 1) / (g + 1))) := by
        let e : Nat → K := fun
          | 0 => a + 1 | 1 => (a - 1) / (a + 1) | 2 => b + 1 | 3 => (b - 1) / (b + 1)
          | 4 => g + 1 | 5 => (g - 1) / (g + 1) | _ => 0
        exact poly_eq_of_norm e
          ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3) *p (PExpr.var 4 *p PExpr.var 5))
          ((PExpr.var 0 *p PExpr.var 2 *p PExpr.var 4) *p (PExpr.var 1 *p PExpr.var 3 *p PExpr.var 5)) rfl

/-- **Obesity-Paradox Logistic Impossibility (Exact Quantitative Ceilings over `RatQ`):**
Under symmetric no-interaction logistic strength `M = OR_AS = OR_US = Γ_Y`:
- At `M = 4` (4-fold odds & mortality), `BF_max(4) = 196 / 169 < 6 / 5` (cannot flip `ρ = 1.2` even to null `1.0`).
- At `M = 7` (7-fold odds & mortality), `BF_max(7) = 700 / 484 < 3 / 2` (cannot flip `ρ = 1.2` to `RR_obs = 0.8`). -/
theorem obesity_paradox_logistic_impossibility :
    (mkQ 4 1 * (mkQ 4 1 + mkQ 3 1) * (mkQ 4 1 + mkQ 3 1)) /
      ((mkQ 3 1 * mkQ 4 1 + mkQ 1 1) * (mkQ 3 1 * mkQ 4 1 + mkQ 1 1)) < mkQ 6 5 ∧
    (mkQ 7 1 * (mkQ 7 1 + mkQ 3 1) * (mkQ 7 1 + mkQ 3 1)) /
      ((mkQ 3 1 * mkQ 7 1 + mkQ 1 1) * (mkQ 3 1 * mkQ 7 1 + mkQ 1 1)) < mkQ 3 2 := by
  constructor
  · have hnum : mkQ 4 1 * (mkQ 4 1 + mkQ 3 1) * (mkQ 4 1 + mkQ 3 1) = mkQ 196 1 := by
      have s : mkQ 4 1 + mkQ 3 1 = mkQ 7 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      have p1 : mkQ 4 1 * mkQ 7 1 = mkQ 28 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [s, p1]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hden : (mkQ 3 1 * mkQ 4 1 + mkQ 1 1) * (mkQ 3 1 * mkQ 4 1 + mkQ 1 1) = mkQ 169 1 := by
      have p1 : mkQ 3 1 * mkQ 4 1 = mkQ 12 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have s : mkQ 12 1 + mkQ 1 1 = mkQ 13 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [p1, s]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hq : mkQ 196 1 / mkQ 169 1 = mkQ 196 169 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
    rw [hnum, hden, hq]
    exact (mkQ_lt_iff 196 6 169 5 (by decide) (by decide)).mpr (by decide)
  · have hnum : mkQ 7 1 * (mkQ 7 1 + mkQ 3 1) * (mkQ 7 1 + mkQ 3 1) = mkQ 700 1 := by
      have s : mkQ 7 1 + mkQ 3 1 = mkQ 10 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      have p1 : mkQ 7 1 * mkQ 10 1 = mkQ 70 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [s, p1]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hden : (mkQ 3 1 * mkQ 7 1 + mkQ 1 1) * (mkQ 3 1 * mkQ 7 1 + mkQ 1 1) = mkQ 484 1 := by
      have p1 : mkQ 3 1 * mkQ 7 1 = mkQ 21 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have s : mkQ 21 1 + mkQ 1 1 = mkQ 22 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [p1, s]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hq : mkQ 700 1 / mkQ 484 1 = mkQ 700 484 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
    rw [hnum, hden, hq]
    exact (mkQ_lt_iff 700 3 484 2 (by decide) (by decide)).mpr (by decide)

/-! ## Section 5: Theorem 3 — Competing-Causes Unboundedness & Exact Paradox Witness -/

/-- **Theorem 3a (Unbounded Selection-Interaction Ratio under Independent Competing Causes):**
Under Rothman's independent sufficient-component-cause incidence
`s_{a,u} = 1 - (1 - p0)(1 - pA)^a (1 - pU)^u` with `p0, pA, pU ∈ (0, 1)`,
the interaction ratio satisfies `κ_S = (s10 * s01) / (s00 * s11) > pA * pU / p0`,
which diverges to `+∞` as baseline risk `p0 → 0`. -/
theorem competing_causes_kappa_unbounded (p0 pA pU : K)
    (hp0 : 0 < p0 ∧ p0 < 1) (hpA : 0 < pA ∧ pA < 1) (hpU : 0 < pU ∧ pU < 1) :
    let s00 := p0
    let s10 := 1 - (1 - p0) * (1 - pA)
    let s01 := 1 - (1 - p0) * (1 - pU)
    let s11 := 1 - (1 - p0) * (1 - pA) * (1 - pU)
    pA * pU / p0 < (s10 * s01) / (s00 * s11) := by
  have h1p0 : 0 < 1 - p0 := sub_pos_of_lt' hp0.2
  have h1pA : 0 < 1 - pA := sub_pos_of_lt' hpA.2
  have h1pU : 0 < 1 - pU := sub_pos_of_lt' hpU.2
  have hs10_gt : pA < 1 - (1 - p0) * (1 - pA) := by
    apply lt_of_sub_pos'
    have hid : (1 - (1 - p0) * (1 - pA)) - pA = p0 * (1 - pA) := by
      let e : Nat → K := fun | 0 => p0 | 1 => pA | _ => 0
      have h := poly_eq_of_norm e ((PExpr.const 1 -p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 1)) -p PExpr.var 1)
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hid]; exact mul_pos' hp0.1 h1pA
  have hs01_gt : pU < 1 - (1 - p0) * (1 - pU) := by
    apply lt_of_sub_pos'
    have hid : (1 - (1 - p0) * (1 - pU)) - pU = p0 * (1 - pU) := by
      let e : Nat → K := fun | 0 => p0 | 1 => pU | _ => 0
      have h := poly_eq_of_norm e ((PExpr.const 1 -p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 1)) -p PExpr.var 1)
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 1)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hid]; exact mul_pos' hp0.1 h1pU
  have hs11_lt1 : 1 - (1 - p0) * (1 - pA) * (1 - pU) < 1 := by
    apply lt_of_sub_pos'
    have hid : 1 - (1 - (1 - p0) * (1 - pA) * (1 - pU)) = (1 - p0) * (1 - pA) * (1 - pU) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
    rw [hid]; exact mul_pos' (mul_pos' h1p0 h1pA) h1pU
  have hs11_pos : 0 < 1 - (1 - p0) * (1 - pA) * (1 - pU) := by
    have hprod_lt1 : (1 - p0) * (1 - pA) * (1 - pU) < 1 := by
      have h1 : (1 - p0) * (1 - pA) < 1 - p0 := by
        have := mul_lt_mul_of_pos_left' h1p0 (by
          apply lt_of_sub_pos'; have : 1 - (1 - pA) = pA := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
          rw [this]; exact hpA.1)
        rw [mul_one'] at this; exact this
      have h2 : (1 - p0) * (1 - pA) < 1 := OrderedField.lt_trans _ _ _ h1 (by
        apply lt_of_sub_pos'; have : 1 - (1 - p0) = p0 := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
        rw [this]; exact hp0.1)
      have h3 : (1 - p0) * (1 - pA) * (1 - pU) < (1 - p0) * (1 - pA) := by
        have := mul_lt_mul_of_pos_left' (mul_pos' h1p0 h1pA) (by
          apply lt_of_sub_pos'; have : 1 - (1 - pU) = pU := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_neg_cancel', zero_add']
          rw [this]; exact hpU.1)
        rw [mul_one'] at this; exact this
      exact OrderedField.lt_trans _ _ _ h3 h2
    exact sub_pos_of_lt' hprod_lt1
  dsimp only
  rw [div_lt_div_iff' hp0.1 (mul_pos' hp0.1 hs11_pos)]
  have h1 : pA * pU * (p0 * (1 - (1 - p0) * (1 - pA) * (1 - pU))) < pA * pU * p0 := by
    have hlt := mul_lt_mul_of_pos_left' hp0.1 hs11_lt1; rw [mul_one'] at hlt
    exact mul_lt_mul_of_pos_left' (mul_pos' hpA.1 hpU.1) hlt
  have h2 : pA * pU < (1 - (1 - p0) * (1 - pA)) * (1 - (1 - p0) * (1 - pU)) :=
    OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' hpU.1 hs10_gt)
      (mul_lt_mul_of_pos_left' (OrderedField.lt_trans 0 pA _ hpA.1 hs10_gt) hs01_gt)
  exact OrderedField.lt_trans _ _ _ h1 (mul_lt_mul_of_pos_right' hp0.1 h2)

/-- **Theorem 3b (Explicit Competing-Causes Survival Paradox Witness over `RatQ`):**
With rare baseline `p0 = 1/100`, modest component risks `pA = pU = 1/10`, mortality span
`Γ_Y = 4` (`r0 = (1/5, 4/5)`), and strictly harmful exposure `ρ = 6/5 = 1.2` in every stratum,
pure collider stratification completely inverts the observed risk ratio to
`obsRR = 4667898 / 6117415 ≈ 0.7631 < 4/5 = 0.8`. -/
def compModel : ColliderModel RatQ 2 where
  pi := fun j => if j.val = 0 then mkQ 3 4 else mkQ 1 4
  s0 := fun j => if j.val = 0 then mkQ 1 100 else mkQ 109 1000
  s1 := fun j => if j.val = 0 then mkQ 109 1000 else mkQ 1981 10000
  r0 := fun j => if j.val = 0 then mkQ 1 5 else mkQ 4 5
  r1 := fun j => if j.val = 0 then mkQ 6 25 else mkQ 24 25
  hpi := fin2_forall _ ((mkQ_le_iff 0 3 1 4 (by decide) (by decide)).mpr (by decide))
                       ((mkQ_le_iff 0 1 1 4 (by decide) (by decide)).mpr (by decide))
  hpi_pos := by
    rw [finSum_two]; simp only [Nat.one_ne_zero, ↓reduceIte]
    have h : mkQ 3 4 + mkQ 1 4 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h]; exact zero_lt_one'
  hs0 := fin2_forall _ ((mkQ_lt_iff 0 1 1 100 (by decide) (by decide)).mpr (by decide))
                       ((mkQ_lt_iff 0 109 1 1000 (by decide) (by decide)).mpr (by decide))
  hs1 := fin2_forall _ ((mkQ_lt_iff 0 109 1 1000 (by decide) (by decide)).mpr (by decide))
                       ((mkQ_lt_iff 0 1981 1 10000 (by decide) (by decide)).mpr (by decide))
  hr0 := fin2_forall _ ((mkQ_lt_iff 0 1 1 5 (by decide) (by decide)).mpr (by decide))
                       ((mkQ_lt_iff 0 4 1 5 (by decide) (by decide)).mpr (by decide))
  hr1 := fin2_forall _ ((mkQ_lt_iff 0 6 1 25 (by decide) (by decide)).mpr (by decide))
                       ((mkQ_lt_iff 0 24 1 25 (by decide) (by decide)).mpr (by decide))

theorem competing_causes_paradox_witness :
    (∀ j, mkQ 6 5 * compModel.r0 j = compModel.r1 j) ∧
    compModel.obsRR = mkQ 4667898 6117415 ∧
    compModel.obsRR < mkQ 4 5 := by
  have hcausal : ∀ j, mkQ 6 5 * compModel.r0 j = compModel.r1 j := fin2_forall _
    (mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide))
    (mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide))
  have hd0 : finSum (fun j => compModel.pi j * compModel.s0 j) = mkQ 139 4000 := by
    rw [finSum_two]; simp only [compModel, Nat.one_ne_zero, ↓reduceIte]
    have p0 : mkQ 3 4 * mkQ 1 100 = mkQ 3 400 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 4 * mkQ 109 1000 = mkQ 109 4000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p0, p1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hd1 : finSum (fun j => compModel.pi j * compModel.s1 j) = mkQ 5251 40000 := by
    rw [finSum_two]; simp only [compModel, Nat.one_ne_zero, ↓reduceIte]
    have p0 : mkQ 3 4 * mkQ 109 1000 = mkQ 327 4000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 4 * mkQ 1981 10000 = mkQ 1981 40000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p0, p1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hn0 : finSum (fun j => compModel.pi j * compModel.s0 j * compModel.r0 j) = mkQ 466 20000 := by
    rw [finSum_two]; simp only [compModel, Nat.one_ne_zero, ↓reduceIte]
    have p0 : mkQ 3 4 * mkQ 1 100 = mkQ 3 400 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q0 : mkQ 3 400 * mkQ 1 5 = mkQ 3 2000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 4 * mkQ 109 1000 = mkQ 109 4000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q1 : mkQ 109 4000 * mkQ 4 5 = mkQ 436 20000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p0, q0, p1, q1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hn1 : finSum (fun j => compModel.pi j * compModel.s1 j * compModel.r1 j) = mkQ 67164 1000000 := by
    rw [finSum_two]; simp only [compModel, Nat.one_ne_zero, ↓reduceIte]
    have p0 : mkQ 3 4 * mkQ 109 1000 = mkQ 327 4000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q0 : mkQ 327 4000 * mkQ 6 25 = mkQ 1962 100000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 4 * mkQ 1981 10000 = mkQ 1981 40000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q1 : mkQ 1981 40000 * mkQ 24 25 = mkQ 47544 1000000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p0, q0, p1, q1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hobs : compModel.obsRR = mkQ 4667898 6117415 := by
    unfold ColliderModel.obsRR ColliderModel.obsRisk1 ColliderModel.obsRisk0
    rw [div_div_div' (ne_of_gt' compModel.denom1_pos) (ne_of_gt' compModel.num0_pos) (ne_of_gt' compModel.denom0_pos)]
    rw [hn1, hd0, hd1, hn0]
    have hN : mkQ 67164 1000000 * mkQ 139 4000 = mkQ 9335796 4000000000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hD : mkQ 5251 40000 * mkQ 466 20000 = mkQ 2446966 800000000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hN, hD]; exact mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  refine ⟨hcausal, hobs, ?_⟩
  rw [hobs]; exact (mkQ_lt_iff 4667898 4 6117415 5 (by decide) (by decide)).mpr (by decide)

/-! ## Section 6: Theorem 4 — Dynamic Frailty-Depletion Hazard Crossover vs. Cumulative-Survival Immunity -/

structure LongitudinalCohort (K : Type u) [OrderedField K] (m : Nat) where
  pi : Fin m → K
  h0 : Fin m → K
  h1 : Fin m → K
  hpi : ∀ j, 0 ≤ pi j
  hpi_pos : 0 < finSum pi
  hh0 : ∀ j, 0 < h0 j ∧ h0 j < 1
  hh1 : ∀ j, 0 < h1 j ∧ h1 j < 1

namespace LongitudinalCohort

def q0 {m : Nat} (C : LongitudinalCohort K m) (j : Fin m) : K := 1 - C.h0 j
def q1 {m : Nat} (C : LongitudinalCohort K m) (j : Fin m) : K := 1 - C.h1 j

def surv0 {m : Nat} (C : LongitudinalCohort K m) (t : Nat) : K :=
  finSum (fun j => C.pi j * powK (C.q0 j) t) / finSum C.pi

def surv1 {m : Nat} (C : LongitudinalCohort K m) (t : Nat) : K :=
  finSum (fun j => C.pi j * powK (C.q1 j) t) / finSum C.pi

def haz0 {m : Nat} (C : LongitudinalCohort K m) (t : Nat) : K :=
  finSum (fun j => C.pi j * powK (C.q0 j) t * C.h0 j) / finSum (fun j => C.pi j * powK (C.q0 j) t)

def haz1 {m : Nat} (C : LongitudinalCohort K m) (t : Nat) : K :=
  finSum (fun j => C.pi j * powK (C.q1 j) t * C.h1 j) / finSum (fun j => C.pi j * powK (C.q1 j) t)

theorem q0_pos {m : Nat} (C : LongitudinalCohort K m) (j : Fin m) : 0 < C.q0 j := sub_pos_of_lt' (C.hh0 j).2
theorem q1_pos {m : Nat} (C : LongitudinalCohort K m) (j : Fin m) : 0 < C.q1 j := sub_pos_of_lt' (C.hh1 j).2

/-- **Theorem 4a (Cumulative-Survival Paradox Immunity):**
If exposure is strictly harmful in every latent frailty stratum (`h0 j < h1 j`),
then cumulative survival NEVER crosses: `surv1 t < surv0 t` for EVERY `t ≥ 1`
and EVERY latent frailty distribution `pi`. -/
theorem cumulative_survival_never_crosses {m : Nat} (C : LongitudinalCohort K m)
    (hharm : ∀ j, C.h0 j < C.h1 j) :
    ∀ t : Nat, 0 < t → C.surv1 t < C.surv0 t := by
  intro t ht
  unfold surv1 surv0
  rw [div_lt_div_iff' C.hpi_pos C.hpi_pos]
  apply mul_lt_mul_of_pos_right' C.hpi_pos
  apply finSum_lt_of_lt_weights C.hpi C.hpi_pos
  intro j
  have hq : C.q1 j < C.q0 j := by
    unfold q1 q0; apply lt_of_sub_pos'
    have hid : (1 - C.h0 j) - (1 - C.h1 j) = C.h1 j - C.h0 j := by
      let e : Nat → K := fun | 0 => C.h0 j | 1 => C.h1 j | _ => 0
      have h := poly_eq_of_norm e ((PExpr.const 1 -p PExpr.var 0) -p (PExpr.const 1 -p PExpr.var 1))
        (PExpr.var 1 -p PExpr.var 0) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hid]; exact sub_pos_of_lt' (hharm j)
  exact powK_lt_powK (C.q1_pos j) hq t ht

/-- **Theorem 4b (Homogeneous Frailty Cannot Produce Hazard Crossover):**
If all strata share the same baseline hazard `h0_c < h1_c`, then `haz0 t < haz1 t`
for every period `t : Nat`. -/
theorem homogeneous_hazard_never_crosses {m : Nat} (C : LongitudinalCohort K m)
    (h0_c h1_c : K) (hlt : h0_c < h1_c)
    (heq0 : ∀ j, C.h0 j = h0_c) (heq1 : ∀ j, C.h1 j = h1_c) :
    ∀ t : Nat, C.haz0 t < C.haz1 t := by
  intro t
  have hd0 : 0 < finSum (fun j => C.pi j * powK (C.q0 j) t) :=
    finSum_pos_of_pos_weights C.hpi C.hpi_pos (fun j => powK_pos (C.q0_pos j) t)
  have hd1 : 0 < finSum (fun j => C.pi j * powK (C.q1 j) t) :=
    finSum_pos_of_pos_weights C.hpi C.hpi_pos (fun j => powK_pos (C.q1_pos j) t)
  have hh0_eq : C.haz0 t = h0_c := by
    unfold haz0
    have h : (fun j => C.pi j * powK (C.q0 j) t * C.h0 j) = (fun j => (C.pi j * powK (C.q0 j) t) * h0_c) :=
      funext fun j => by rw [heq0 j]
    rw [h, finSum_mul_right, mul_comm' _ h0_c, mul_div_cancel_right' _ (ne_of_gt' hd0)]
  have hh1_eq : C.haz1 t = h1_c := by
    unfold haz1
    have h : (fun j => C.pi j * powK (C.q1 j) t * C.h1 j) = (fun j => (C.pi j * powK (C.q1 j) t) * h1_c) :=
      funext fun j => by rw [heq1 j]
    rw [h, finSum_mul_right, mul_comm' _ h1_c, mul_div_cancel_right' _ (ne_of_gt' hd1)]
  rw [hh0_eq, hh1_eq]; exact hlt

end LongitudinalCohort

/-- **Theorem 4c (Frailty-Depletion Hazard Crossover Witness under Exact Proportional Hazards `ρ = 3/2`):**
Even when exposure multiplies every individual's mortality hazard by `ρ = 3/2 > 1`
(`h0 = (1/10, 3/5)`, `h1 = (3/20, 9/10)`, `π = (1/2, 1/2)`), the observed period-1
conditional hazard flips to `haz1 1 = 87/380 < 33/130 = haz0 1`, while cumulative
survival `surv1 t < surv0 t` never crosses for any `t ≥ 1`. -/
def frailtyCohort : LongitudinalCohort RatQ 2 where
  pi := fun _ => mkQ 1 2
  h0 := fun j => if j.val = 0 then mkQ 1 10 else mkQ 3 5
  h1 := fun j => if j.val = 0 then mkQ 3 20 else mkQ 9 10
  hpi := fun _ => (mkQ_le_iff 0 1 1 2 (by decide) (by decide)).mpr (by decide)
  hpi_pos := by
    rw [finSum_two]
    have h : mkQ 1 2 + mkQ 1 2 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h]; exact zero_lt_one'
  hh0 := fin2_forall _
    ⟨(mkQ_lt_iff 0 1 1 10 (by decide) (by decide)).mpr (by decide),
     (mkQ_lt_iff 1 1 10 1 (by decide) (by decide)).mpr (by decide)⟩
    ⟨(mkQ_lt_iff 0 3 1 5 (by decide) (by decide)).mpr (by decide),
     (mkQ_lt_iff 3 1 5 1 (by decide) (by decide)).mpr (by decide)⟩
  hh1 := fin2_forall _
    ⟨(mkQ_lt_iff 0 3 1 20 (by decide) (by decide)).mpr (by decide),
     (mkQ_lt_iff 3 1 20 1 (by decide) (by decide)).mpr (by decide)⟩
    ⟨(mkQ_lt_iff 0 9 1 10 (by decide) (by decide)).mpr (by decide),
     (mkQ_lt_iff 9 1 10 1 (by decide) (by decide)).mpr (by decide)⟩

theorem frailty_depletion_hazard_crossover_witness :
    (∀ j, mkQ 3 2 * frailtyCohort.h0 j = frailtyCohort.h1 j) ∧
    frailtyCohort.haz0 0 < frailtyCohort.haz1 0 ∧
    frailtyCohort.haz1 1 = mkQ 87 380 ∧
    frailtyCohort.haz0 1 = mkQ 33 130 ∧
    frailtyCohort.haz1 1 < frailtyCohort.haz0 1 ∧
    (∀ t : Nat, 0 < t → frailtyCohort.surv1 t < frailtyCohort.surv0 t) := by
  have hprop : ∀ j, mkQ 3 2 * frailtyCohort.h0 j = frailtyCohort.h1 j := fin2_forall _
    (mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide))
    (mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide))
  have hharm : ∀ j, frailtyCohort.h0 j < frailtyCohort.h1 j := fin2_forall _
    ((mkQ_lt_iff 1 3 10 20 (by decide) (by decide)).mpr (by decide))
    ((mkQ_lt_iff 3 9 5 10 (by decide) (by decide)).mpr (by decide))
  have hh0_0 : frailtyCohort.haz0 0 = mkQ 7 20 := by
    unfold LongitudinalCohort.haz0; rw [finSum_two, finSum_two]; simp only [frailtyCohort, powK, Nat.one_ne_zero, ↓reduceIte, mul_one']
    have hden : mkQ 1 2 + mkQ 1 2 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p0 : mkQ 1 2 * mkQ 1 10 = mkQ 1 20 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 2 * mkQ 3 5 = mkQ 3 10 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hnum : mkQ 1 20 + mkQ 3 10 = mkQ 7 20 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hden, p0, p1, hnum]; exact mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hh1_0 : frailtyCohort.haz1 0 = mkQ 21 40 := by
    unfold LongitudinalCohort.haz1; rw [finSum_two, finSum_two]; simp only [frailtyCohort, powK, Nat.one_ne_zero, ↓reduceIte, mul_one']
    have hden : mkQ 1 2 + mkQ 1 2 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p0 : mkQ 1 2 * mkQ 3 20 = mkQ 3 40 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p1 : mkQ 1 2 * mkQ 9 10 = mkQ 9 20 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hnum : mkQ 3 40 + mkQ 9 20 = mkQ 21 40 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hden, p0, p1, hnum]; exact mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hh0_1 : frailtyCohort.haz0 1 = mkQ 33 130 := by
    unfold LongitudinalCohort.haz0 LongitudinalCohort.q0; rw [finSum_two, finSum_two]; simp only [frailtyCohort, powK, Nat.one_ne_zero, ↓reduceIte, one_mul']
    have q0 : (1 : RatQ) - mkQ 1 10 = mkQ 9 10 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q1 : (1 : RatQ) - mkQ 3 5 = mkQ 2 5 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [q0, q1]
    have d0 : mkQ 1 2 * mkQ 9 10 = mkQ 9 20 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have d1 : mkQ 1 2 * mkQ 2 5 = mkQ 1 5 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hden : mkQ 9 20 + mkQ 1 5 = mkQ 13 20 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have n0 : mkQ 9 20 * mkQ 1 10 = mkQ 9 200 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have n1 : mkQ 1 5 * mkQ 3 5 = mkQ 3 25 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hnum : mkQ 9 200 + mkQ 3 25 = mkQ 33 200 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [d0, d1, hden, n0, n1, hnum]; exact mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hh1_1 : frailtyCohort.haz1 1 = mkQ 87 380 := by
    unfold LongitudinalCohort.haz1 LongitudinalCohort.q1; rw [finSum_two, finSum_two]; simp only [frailtyCohort, powK, Nat.one_ne_zero, ↓reduceIte, one_mul']
    have q0 : (1 : RatQ) - mkQ 3 20 = mkQ 17 20 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    have q1 : (1 : RatQ) - mkQ 9 10 = mkQ 1 10 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [q0, q1]
    have d0 : mkQ 1 2 * mkQ 17 20 = mkQ 17 40 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have d1 : mkQ 1 2 * mkQ 1 10 = mkQ 1 20 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hden : mkQ 17 40 + mkQ 1 20 = mkQ 19 40 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have n0 : mkQ 17 40 * mkQ 3 20 = mkQ 51 800 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have n1 : mkQ 1 20 * mkQ 9 10 = mkQ 9 200 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hnum : mkQ 51 800 + mkQ 9 200 = mkQ 87 800 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [d0, d1, hden, n0, n1, hnum]; exact mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  refine ⟨hprop, ?_, hh1_1, hh0_1, ?_, frailtyCohort.cumulative_survival_never_crosses hharm⟩
  · rw [hh0_0, hh1_0]; exact (mkQ_lt_iff 7 21 20 40 (by decide) (by decide)).mpr (by decide)
  · rw [hh1_1, hh0_1]; exact (mkQ_lt_iff 87 33 380 130 (by decide) (by decide)).mpr (by decide)

end OrderedFieldCore

end HLTH20152

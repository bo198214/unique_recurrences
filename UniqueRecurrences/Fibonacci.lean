/-
# Entire solutions of the Fibonacci recurrence

Main results:
* `FibEntire.eq_general`: growth `o(exp (2π |Im z|))` on the strip `0 ≤ Re z ≤ 2` leaves a
  three-dimensional space of solutions;
* `FibEntire.eq_fibSol`: with `F 0 = 0`, `F 1 = 1`, exactly the family `fibSol τ`, `τ : ℂ`;
* conditions that single out members of the family (`τ = 0`, `τ = i`, `τ = ±i`).
-/
import UniqueRecurrences.Periodic

open Complex

namespace UniqueRecurrences

/-- `log φ`, as a real number. -/
noncomputable def L : ℝ := Real.log Real.goldenRatio

/-- `φ ^ z` with the real logarithm of the golden ratio. -/
noncomputable def phiPow (z : ℂ) : ℂ := exp (L * z)

/-- Entire functions satisfying the Fibonacci recurrence on all of `ℂ`. -/
structure FibEntire (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  recur : ∀ z, F (z + 2) = F (z + 1) + F z

/-- `F z = o(exp (2π |Im z|))` as `|Im z| → ∞`, uniformly on the strip `0 ≤ Re z ≤ 2`. -/
def StripGrowth (F : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → Y ≤ |z.im| →
    ‖F z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|)

/-- The family of solutions `(φ^z - (cos πz + τ sin πz) φ^(-z)) / √5`. -/
noncomputable def fibSol (τ z : ℂ) : ℂ :=
  (phiPow z - (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z)) / (√5 : ℝ)

/-- The Cassini expression `F(z+1) F(z-1) - F(z)^2`; at an integer `n` it equals `(-1)^n`
for the Fibonacci numbers. -/
def cassini (F : ℂ → ℂ) (z : ℂ) : ℂ := F (z + 1) * F (z - 1) - F z ^ 2

/-! ### Elementary facts -/

local notation "φ" => ((Real.goldenRatio : ℝ) : ℂ)
local notation "ψ" => ((Real.goldenConj : ℝ) : ℂ)
local notation "s5" => (((√5 : ℝ)) : ℂ)

lemma L_pos : 0 < L := Real.log_pos Real.one_lt_goldenRatio

lemma exp_L : Real.exp L = Real.goldenRatio := Real.exp_log Real.goldenRatio_pos

lemma s5_ne : s5 ≠ 0 := by
  simp

lemma s5_sq : s5 ^ 2 = 5 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma phi_mul_psi : φ * ψ = -1 := by exact_mod_cast Real.goldenRatio_mul_goldenConj
lemma phi_sub_psi : φ - ψ = s5 := by exact_mod_cast Real.goldenRatio_sub_goldenConj
lemma phi_add_psi : φ + ψ = 1 := by exact_mod_cast Real.goldenRatio_add_goldenConj
lemma phi_sq : φ ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq

lemma phiPow_ne (z : ℂ) : phiPow z ≠ 0 := exp_ne_zero _

@[simp] lemma phiPow_zero : phiPow 0 = 1 := by simp [phiPow]

lemma phiPow_add (z w : ℂ) : phiPow (z + w) = phiPow z * phiPow w := by
  simp [phiPow, mul_add, exp_add]

lemma phiPow_one : phiPow 1 = φ := by
  rw [phiPow, mul_one, ← ofReal_exp, exp_L]

lemma phiPow_neg_one : phiPow (-1) = -ψ := by
  have h := phiPow_add 1 (-1)
  rw [add_neg_cancel, phiPow_zero, phiPow_one] at h
  linear_combination ψ * h + phiPow (-1) * phi_mul_psi

lemma phiPow_mul_neg (z : ℂ) : phiPow z * phiPow (-z) = 1 := by
  rw [← phiPow_add]; simp

lemma norm_phiPow (z : ℂ) : ‖phiPow z‖ = Real.exp (L * z.re) := by
  simp [phiPow, norm_exp]

lemma differentiable_phiPow : Differentiable ℂ phiPow := by
  unfold phiPow; fun_prop

lemma cos_pi_add_one (z : ℂ) : cos (Real.pi * (z + 1)) = -cos (Real.pi * z) := by
  rw [mul_add, mul_one, cos_add_pi]

lemma sin_pi_add_one (z : ℂ) : sin (Real.pi * (z + 1)) = -sin (Real.pi * z) := by
  rw [mul_add, mul_one, sin_add_pi]

lemma cos_pi_sub_one (z : ℂ) : cos (Real.pi * (z - 1)) = -cos (Real.pi * z) := by
  rw [mul_sub, mul_one, cos_sub_pi]

lemma sin_pi_sub_one (z : ℂ) : sin (Real.pi * (z - 1)) = -sin (Real.pi * z) := by
  rw [mul_sub, mul_one, sin_sub_pi]

lemma norm_exp_pi_I (z : ℂ) : ‖exp (Real.pi * I * z)‖ = Real.exp (-(Real.pi * z.im)) := by
  simp [norm_exp]

lemma norm_exp_neg_pi_I (z : ℂ) : ‖exp (-(Real.pi * I * z))‖ = Real.exp (Real.pi * z.im) := by
  simp [norm_exp]

lemma cos_add_sin_eq (a b z : ℂ) :
    a * exp (-(Real.pi * I * z)) + b * exp (Real.pi * I * z)
      = (a + b) * cos (Real.pi * z) + (I * (b - a)) * sin (Real.pi * z) := by
  have e1 : (Real.pi * I * z : ℂ) = (Real.pi * z) * I := by ring
  have e2 : (-(Real.pi * I * z) : ℂ) = -(Real.pi * z) * I := by ring
  rw [e2, e1, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  ring

/-! ### Structure of solutions -/

/-- Every solution is `(P(z) φ^z - H(z) φ^(-z)) / √5` with `P` entire 1-periodic and
`H` entire 1-antiperiodic. (Then `H(z) φ^(-z) = P₂(z) ψ^z` with `P₂ = exp (-iπz) H` periodic.) -/
theorem FibEntire.exists_periodic {F : ℂ → ℂ} (hF : FibEntire F) :
    ∃ P H : ℂ → ℂ, Differentiable ℂ P ∧ Differentiable ℂ H ∧
      (∀ z, P (z + 1) = P z) ∧ (∀ z, H (z + 1) = -H z) ∧
      (∀ z, P z = (F (z + 1) - ψ * F z) * phiPow (-z)) ∧
      (∀ z, H z = (F (z + 1) - φ * F z) * phiPow z) ∧
      ∀ z, F z = (P z * phiPow z - H z * phiPow (-z)) / s5 := by
  have hd := hF.diff
  have hp := differentiable_phiPow
  refine ⟨fun z => (F (z + 1) - ψ * F z) * phiPow (-z), fun z => (F (z + 1) - φ * F z) * phiPow z,
    by fun_prop, by fun_prop, fun z => ?_, fun z => ?_, fun _ => rfl, fun _ => rfl, fun z => ?_⟩
  · have h := hF.recur z
    have e : z + 1 + 1 = z + 2 := by ring
    have e' : -(z + 1) = -z + -1 := by ring
    simp only [e, e', h, phiPow_add, phiPow_neg_one]
    have h2 : ψ ^ 2 = ψ + 1 := by exact_mod_cast Real.goldenConj_sq
    linear_combination phiPow (-z) * F (z + 1) * h2
  · have h := hF.recur z
    have e : z + 1 + 1 = z + 2 := by ring
    simp only [e, h, phiPow_add, phiPow_one]
    linear_combination -phiPow z * F (z + 1) * phi_sq
  · have h := phiPow_mul_neg z
    rw [eq_div_iff s5_ne, ← phi_sub_psi]
    linear_combination -(φ - ψ) * F z * h

/-- Conversely every such pair gives a solution. -/
theorem fibEntire_of_periodic {P H : ℂ → ℂ} (hP : Differentiable ℂ P) (hH : Differentiable ℂ H)
    (hP1 : ∀ z, P (z + 1) = P z) (hH1 : ∀ z, H (z + 1) = -H z) :
    FibEntire fun z => (P z * phiPow z - H z * phiPow (-z)) / s5 := by
  have hp := differentiable_phiPow
  refine ⟨by fun_prop, fun z => ?_⟩
  have e : z + 2 = z + 1 + 1 := by ring
  have e' : -(z + 1) = -z + -1 := by ring
  have e'' : -(z + 1 + 1) = -z + -1 + -1 := by ring
  simp only [e, e', e'', hP1, hH1, phiPow_add, phiPow_one, phiPow_neg_one]
  have h1 := phi_sq
  have h2 : ψ ^ 2 = ψ + 1 := by exact_mod_cast Real.goldenConj_sq
  rw [← add_div]
  congr 1
  linear_combination P z * phiPow z * h1 - H z * phiPow (-z) * h2

/-- A solution with initial values `0, 1` interpolates the Fibonacci numbers. -/
theorem FibEntire.apply_natCast {F : ℂ → ℂ} (hF : FibEntire F) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (n : ℕ) : F n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more n ih1 ih2 =>
    have h := hF.recur n
    push_cast at ih2 ⊢
    rw [h, ih2, ih1, Nat.fib_add_two]
    push_cast; ring

/-- The Cassini expression of any solution is the product `P H` of its two coefficients. -/
theorem cassini_of_periodic {P H : ℂ → ℂ}
    (hP1 : ∀ z, P (z + 1) = P z) (hH1 : ∀ z, H (z + 1) = -H z) (z : ℂ) :
    cassini (fun z => (P z * phiPow z - H z * phiPow (-z)) / s5) z = P z * H z := by
  have p : P (z - 1) = P z := by rw [← hP1 (z - 1), sub_add_cancel]
  have q : H (z - 1) = -H z := by rw [← neg_eq_iff_eq_neg, ← hH1 (z - 1), sub_add_cancel]
  have e1 : -(z + 1) = -z + -1 := by ring
  have e2 : -(z - 1) = -z + 1 := by ring
  have e3 : phiPow (z - 1) = phiPow z * phiPow (-1) := by rw [← phiPow_add, sub_eq_add_neg]
  have h := phiPow_mul_neg z
  have h2 : ψ ^ 2 = ψ + 1 := by exact_mod_cast Real.goldenConj_sq
  have h5 := s5_sq
  simp only [cassini, hP1, hH1, p, q, e1, e2, e3, phiPow_add, phiPow_one, phiPow_neg_one]
  field_simp
  rw [h5]
  linear_combination (-(P z * phiPow z) ^ 2 - (H z * phiPow (-z)) ^ 2) * phi_mul_psi
    + P z * H z * phiPow z * phiPow (-z) * (phi_sq + h2 + phi_add_psi) + 5 * P z * H z * h

/-! ### The growth condition -/

private lemma norm_psi_le : ‖ψ‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨Real.neg_one_lt_goldenConj.le, by linarith [Real.goldenConj_neg]⟩

private lemma norm_phi_le : ‖φ‖ ≤ 2 := by
  rw [norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
  exact Real.goldenRatio_lt_two.le

private lemma exists_int_strip (z : ℂ) : ∃ n : ℤ, 0 ≤ (z - n).re ∧ (z - n).re ≤ 1 ∧
    (z - n).im = z.im := by
  refine ⟨⌊z.re⌋, ?_, ?_, ?_⟩
  · simp
  · have := Int.lt_floor_add_one z.re
    simp only [sub_re, intCast_re]; linarith
  · simp

/-- **Structure theorem.** A solution with growth `o(exp (2π |Im z|))` on `0 ≤ Re z ≤ 2` lies in an
explicit three-dimensional space. -/
theorem FibEntire.eq_general {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F) :
    ∃ c a b : ℂ, ∀ z, F z = (c * phiPow z
      - (a * exp (-(Real.pi * I * z)) + b * exp (Real.pi * I * z)) * phiPow (-z)) / s5 := by
  obtain ⟨P, H, dP, dH, pP, pH, eP, eH, eF⟩ := hF.exists_periodic
  -- growth of `P` and of `H`
  have base : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → Y ≤ |z.im| →
      ‖P z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|) ∧
      ‖H z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|) := by
    intro ε hε
    obtain ⟨Y, hY⟩ := hG (ε / 6) (by positivity)
    refine ⟨Y, fun z h0 h1 hy => ?_⟩
    have f0 := hY z h0 (by linarith) hy
    have f1 := hY (z + 1) (by simp; linarith) (by simp; linarith) (by simpa using hy)
    simp only [add_im, one_im, add_zero] at f1
    set E := Real.exp (2 * Real.pi * |z.im|)
    have hE : 0 < E := Real.exp_pos _
    have n1 : ‖phiPow (-z)‖ ≤ 1 := by
      rw [norm_phiPow, Real.exp_le_one_iff]
      simp only [neg_re]; nlinarith [L_pos]
    have n2 : ‖phiPow z‖ ≤ 2 := by
      rw [norm_phiPow]
      calc Real.exp (L * z.re) ≤ Real.exp L := Real.exp_le_exp.2 (by nlinarith [L_pos])
        _ ≤ 2 := by rw [exp_L]; exact Real.goldenRatio_lt_two.le
    constructor
    · rw [eP, norm_mul]
      have : ‖F (z + 1) - ψ * F z‖ ≤ ε / 6 * E + 1 * (ε / 6 * E) := by
        refine (norm_sub_le _ _).trans (add_le_add f1 ?_)
        rw [norm_mul]; exact mul_le_mul norm_psi_le f0 (norm_nonneg _) zero_le_one
      calc _ ≤ (ε / 6 * E + 1 * (ε / 6 * E)) * 1 :=
            mul_le_mul this n1 (norm_nonneg _) (by positivity)
        _ ≤ ε * E := by nlinarith [mul_pos hε hE]
    · rw [eH, norm_mul]
      have : ‖F (z + 1) - φ * F z‖ ≤ ε / 6 * E + 2 * (ε / 6 * E) := by
        refine (norm_sub_le _ _).trans (add_le_add f1 ?_)
        rw [norm_mul]; exact mul_le_mul norm_phi_le f0 (norm_nonneg _) zero_le_two
      calc _ ≤ (ε / 6 * E + 2 * (ε / 6 * E)) * 2 :=
            mul_le_mul this n2 (norm_nonneg _) (by positivity)
        _ = ε * E := by ring
  -- the periodic function `H(z) exp (iπz)`
  set Q : ℂ → ℂ := fun z => H z * exp (Real.pi * I * z) with hQ
  have pQ : ∀ z, Q (z + 1) = Q z := by
    intro z
    simp only [hQ, pH, mul_add, mul_one, exp_add, exp_pi_mul_I]; ring
  have dQ : Differentiable ℂ Q := by fun_prop
  have shift : ∀ {R : ℂ → ℂ}, (∀ z, R (z + 1) = R z) → ∀ z (n : ℤ), R (z - n) = R z := by
    intro R hR z n
    exact Function.Periodic.sub_int_mul_eq (f := R) (c := 1) hR n |> fun h => by simpa using h
  have baseP : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, Y ≤ |z.im| →
      ‖P z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|) := by
    intro ε hε
    obtain ⟨Y, hY⟩ := base ε hε
    refine ⟨Y, fun z hz => ?_⟩
    obtain ⟨n, h0, h1, h2⟩ := exists_int_strip z
    have := (hY (z - n) h0 h1 (by rwa [h2])).1
    rwa [shift pP, h2] at this
  have baseQ : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, Y ≤ |z.im| →
      ‖Q z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|) * Real.exp (-(Real.pi * z.im)) := by
    intro ε hε
    obtain ⟨Y, hY⟩ := base ε hε
    refine ⟨Y, fun z hz => ?_⟩
    obtain ⟨n, h0, h1, h2⟩ := exists_int_strip z
    have := (hY (z - n) h0 h1 (by rwa [h2])).2
    rw [← shift pQ z n, hQ]
    simp only
    rw [norm_mul, norm_exp_pi_I, h2]
    rw [h2] at this
    gcongr
  obtain ⟨p, hp⟩ := periodic_eq_sum_of_growth dP pP 0
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := baseP ε hε
      refine ⟨max Y 0, fun z hz => ?_⟩
      have h0 : 0 ≤ z.im := (le_max_right _ _).trans hz
      simpa [abs_of_nonneg h0] using hY z (by rw [abs_of_nonneg h0]; exact (le_max_left _ _).trans hz))
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := baseP ε hε
      refine ⟨max Y 0, fun z hz => ?_⟩
      have h0 : z.im ≤ 0 := by linarith [(le_max_right Y 0).trans hz]
      simpa [abs_of_nonpos h0] using hY z (by rw [abs_of_nonpos h0]; exact (le_max_left _ _).trans hz))
  obtain ⟨q, hq⟩ := periodic_eq_sum_of_growth dQ pQ 1
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := baseQ ε hε
      refine ⟨max Y 0, fun z hz => ?_⟩
      have h0 : 0 ≤ z.im := (le_max_right _ _).trans hz
      have := hY z (by rw [abs_of_nonneg h0]; exact (le_max_left _ _).trans hz)
      rw [abs_of_nonneg h0] at this
      refine this.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := baseQ ε hε
      refine ⟨max Y 0, fun z hz => ?_⟩
      have h0 : z.im ≤ 0 := by linarith [(le_max_right Y 0).trans hz]
      have := hY z (by rw [abs_of_nonpos h0]; exact (le_max_left _ _).trans hz)
      rw [abs_of_nonpos h0, mul_assoc, ← Real.exp_add] at this
      refine this.trans ?_
      gcongr
      push_cast
      nlinarith [mul_nonneg Real.pi_pos.le (neg_nonneg.2 h0)])
  refine ⟨p 0, q 0, q 1, fun z => ?_⟩
  have h1 : P z = p 0 := by simpa using hp z
  have h2 : H z * exp (Real.pi * I * z) = q 0 + q 1 * exp (2 * Real.pi * I * z) := by
    simpa [hQ, Finset.sum_range_succ] using hq z
  have e2 : exp (2 * Real.pi * I * z) = exp (Real.pi * I * z) * exp (Real.pi * I * z) := by
    rw [← exp_add]; ring_nf
  have e3 : exp (Real.pi * I * z) * exp (-(Real.pi * I * z)) = 1 := by
    rw [← exp_add]; simp
  have h3 : H z = q 0 * exp (-(Real.pi * I * z)) + q 1 * exp (Real.pi * I * z) := by
    rw [e2] at h2
    linear_combination exp (-(Real.pi * I * z)) * h2 - H z * e3
      + q 1 * exp (Real.pi * I * z) * e3
  rw [eF, h1, h3]

/-- **One-parameter theorem.** With the initial values `0, 1` the solutions of growth
`o(exp (2π |Im z|))` are among the `fibSol τ`. -/
theorem FibEntire.eq_fibSol {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) : ∃ τ : ℂ, F = fibSol τ := by
  obtain ⟨c, a, b, h⟩ := hF.eq_general hG
  have e0 := h 0
  have e1 := h 1
  rw [h0, eq_div_iff s5_ne] at e0
  rw [h1, eq_div_iff s5_ne, phiPow_one, phiPow_neg_one, cos_add_sin_eq] at e1
  simp only [mul_zero, neg_zero, exp_zero, phiPow_zero, mul_one, zero_mul] at e0
  have hs : sin (Real.pi : ℂ) = 0 := sin_pi
  simp only [mul_one, cos_pi, hs, mul_zero, add_zero] at e1
  have hc : c = 1 := by
    refine mul_right_cancel₀ s5_ne ?_
    linear_combination -e1 + ψ * e0 - c * phi_sub_psi
  have hab : a + b = 1 := by linear_combination hc + e0
  refine ⟨I * (b - a), funext fun z => ?_⟩
  rw [h z, cos_add_sin_eq, hc, hab, fibSol]; ring

/-- Every member of the family is an entire solution with the right initial values. -/
theorem fibSol_fibEntire (τ : ℂ) : FibEntire (fibSol τ) := by
  have := fibEntire_of_periodic (P := fun _ => 1)
    (H := fun z => cos (Real.pi * z) + τ * sin (Real.pi * z)) (by fun_prop) (by fun_prop)
    (fun _ => rfl) (fun z => by rw [cos_pi_add_one, sin_pi_add_one]; ring)
  have e : fibSol τ = fun z => (1 * phiPow z
      - (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z)) / s5 := by
    funext z; rw [one_mul, fibSol]
  rw [e]; exact this

@[simp] theorem fibSol_zero (τ : ℂ) : fibSol τ 0 = 0 := by simp [fibSol]

@[simp] theorem fibSol_one (τ : ℂ) : fibSol τ 1 = 1 := by
  have hs : sin (Real.pi : ℂ) = 0 := sin_pi
  rw [fibSol, phiPow_one, phiPow_neg_one, mul_one, cos_pi, hs, div_eq_one_iff_eq s5_ne,
    ← phi_sub_psi]
  ring

private lemma norm_cos_le (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simpa using neg_le_abs w.im)
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simpa using le_abs_self w.im)
  rw [cos, norm_div]
  have := norm_add_le (exp (w * I)) (exp (-w * I))
  simp only [norm_ofNat]; linarith

private lemma norm_sin_le (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simpa using neg_le_abs w.im)
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simpa using le_abs_self w.im)
  rw [sin, norm_div, norm_mul, norm_I, mul_one]
  have := norm_sub_le (exp (-w * I)) (exp (w * I))
  simp only [norm_ofNat]; linarith

/-- In fact `|fibSol τ z| ≤ C exp (π |Im z|)` on the strip. -/
theorem fibSol_growth (τ : ℂ) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 →
    ‖fibSol τ z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  refine ⟨Real.exp (L * 2) + (1 + ‖τ‖), by positivity, fun z h0 h2 => ?_⟩
  have hi : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hc := norm_cos_le (Real.pi * z)
  have hs := norm_sin_le (Real.pi * z)
  rw [hi] at hc hs
  set E := Real.exp (Real.pi * |z.im|)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have p1 : ‖phiPow z‖ ≤ Real.exp (L * 2) := by
    rw [norm_phiPow]; exact Real.exp_le_exp.2 (by nlinarith [L_pos])
  have p2 : ‖phiPow (-z)‖ ≤ 1 := by
    rw [norm_phiPow, Real.exp_le_one_iff]
    simp only [neg_re]; nlinarith [L_pos]
  have h5 : 1 ≤ ‖s5‖ := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]; norm_num
  have hH : ‖cos (Real.pi * z) + τ * sin (Real.pi * z)‖ ≤ (1 + ‖τ‖) * E := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; nlinarith [norm_nonneg τ, mul_le_mul_of_nonneg_left hs (norm_nonneg τ)]
  rw [fibSol, norm_div]
  refine (div_le_self (norm_nonneg _) h5).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, add_mul]
  refine add_le_add (p1.trans (le_mul_of_one_le_right (Real.exp_pos _).le hE)) ?_
  calc _ ≤ (1 + ‖τ‖) * E * 1 := mul_le_mul hH p2 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma stripGrowth_of_exp_pi {F : ℂ → ℂ} {C : ℝ} (hC : 0 < C)
    (h : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ C * Real.exp (Real.pi * |z.im|)) :
    StripGrowth F := by
  intro ε hε
  refine ⟨Real.log (C / ε) / Real.pi, fun z h0 h2 hy => (h z h0 h2).trans ?_⟩
  have h1 : C / ε ≤ Real.exp (Real.pi * |z.im|) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rwa [div_le_iff₀' Real.pi_pos] at hy
  rw [div_le_iff₀' hε] at h1
  have : 2 * Real.pi * |z.im| = Real.pi * |z.im| + Real.pi * |z.im| := by ring
  rw [this, Real.exp_add, ← mul_assoc]
  gcongr

theorem fibSol_stripGrowth (τ : ℂ) : StripGrowth (fibSol τ) := by
  obtain ⟨C, hC, h⟩ := fibSol_growth τ
  exact stripGrowth_of_exp_pi hC h

end UniqueRecurrences

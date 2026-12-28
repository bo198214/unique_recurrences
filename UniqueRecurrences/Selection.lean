/-
# Conditions that select one member of the family `fibSol τ`

* real on the real axis: `τ` real;
* bounded for `Im z ≥ 0` on the strip: `τ = i`, the golden-ratio formula with `ψ^z = exp(iπz) φ^(-z)`;
* bounded on the whole strip: impossible;
* `F(2z) = F(z) (F(z+1) + F(z-1))`: `τ = ± i`;
* Cassini expression even: `τ = 0`;
* real, and Cassini expression at most `1` in modulus on `ℝ`: `τ = 0`;
* real, and `|F x| φ^x ≤ 1/√5 + o(1)` for `x → -∞`: `τ = 0`.
-/
import UniqueRecurrences.Fibonacci

open Complex

namespace UniqueRecurrences

local notation "φ" => ((Real.goldenRatio : ℝ) : ℂ)
local notation "ψ" => ((Real.goldenConj : ℝ) : ℂ)
local notation "s5" => (((√5 : ℝ)) : ℂ)

lemma s5_mul_fibSol (τ z : ℂ) : s5 * fibSol τ z
    = phiPow z - (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z) := by
  rw [fibSol, mul_div_cancel₀ _ s5_ne]

private lemma cos_half : cos (Real.pi * (1 / 2 : ℂ)) = 0 := by
  rw [mul_one_div]; exact cos_pi_div_two

private lemma sin_half : sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
  rw [mul_one_div]; exact sin_pi_div_two

lemma fibSol_injective : Function.Injective fibSol := by
  intro τ σ h
  have h1 := congrArg (fun f => s5 * f (1 / 2)) h
  simp only [s5_mul_fibSol, cos_half, sin_half] at h1
  refine mul_right_cancel₀ (phiPow_ne (-(1 / 2))) ?_
  linear_combination -h1

/-! ### The Cassini expression -/

/-- `F(z+1) F(z-1) - F(z)^2 = cos πz + τ sin πz` for `F = fibSol τ`. -/
theorem cassini_fibSol (τ z : ℂ) :
    cassini (fibSol τ) z = cos (Real.pi * z) + τ * sin (Real.pi * z) := by
  have a := s5_mul_fibSol τ z
  have b := s5_mul_fibSol τ (z + 1)
  have c := s5_mul_fibSol τ (z - 1)
  have e1 : -(z + 1) = -z + -1 := by ring
  have e2 : -(z - 1) = -z + 1 := by ring
  rw [cos_pi_add_one, sin_pi_add_one, e1, phiPow_add, phiPow_add, phiPow_one, phiPow_neg_one] at b
  rw [cos_pi_sub_one, sin_pi_sub_one, e2, sub_eq_add_neg z 1, phiPow_add, phiPow_add, phiPow_one,
    phiPow_neg_one, ← sub_eq_add_neg] at c
  set D := cos (Real.pi * z) + τ * sin (Real.pi * z) with hD
  have b' : s5 * fibSol τ (z + 1) = phiPow z * φ - D * phiPow (-z) * ψ := by rw [b, hD]; ring
  have c' : s5 * fibSol τ (z - 1) = -phiPow z * ψ + D * phiPow (-z) * φ := by rw [c, hD]; ring
  have h := phiPow_mul_neg z
  have h2 : ψ ^ 2 = ψ + 1 := by exact_mod_cast Real.goldenConj_sq
  have key : (5 : ℂ) * cassini (fibSol τ) z = 5 * D := by
    have : (5 : ℂ) * cassini (fibSol τ) z = (s5 * fibSol τ (z + 1)) * (s5 * fibSol τ (z - 1))
        - (s5 * fibSol τ z) ^ 2 := by
      rw [← s5_sq, cassini]; ring
    rw [this, a, b', c']
    linear_combination (-phiPow z ^ 2 - D ^ 2 * phiPow (-z) ^ 2) * phi_mul_psi
      + D * phiPow z * phiPow (-z) * (phi_sq + h2 + phi_add_psi) + 5 * D * h
  exact mul_left_cancel₀ (by norm_num) key

/-! ### Reality -/

/-- `fibSol t` is real on the real axis if `t` is real. -/
theorem fibSol_real (t x : ℝ) : (fibSol t x).im = 0 := by
  have : fibSol t x = (((Real.exp (L * x) - (Real.cos (Real.pi * x) + t * Real.sin (Real.pi * x))
      * Real.exp (L * -x)) / √5 : ℝ) : ℂ) := by
    simp only [fibSol, phiPow]; push_cast; rfl
  rw [this, ofReal_im]

lemma real_param {τ : ℂ} (h : (fibSol τ (1 / 2)).im = 0) : ∃ t : ℝ, τ = t := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, fibSol τ (1 / 2) = r := ⟨_, (conj_eq_iff_re.1 (conj_eq_iff_im.2 h)).symm⟩
  have e := s5_mul_fibSol τ (1 / 2)
  rw [cos_half, sin_half, hr] at e
  have p : phiPow (1 / 2) = ((Real.exp (L * (1 / 2)) : ℝ) : ℂ) := by simp [phiPow]
  refine ⟨(Real.exp (L * (1 / 2)) - √5 * r) * Real.exp (L * (1 / 2)), ?_⟩
  push_cast
  have p' : exp (L * (1 / 2 : ℂ)) = phiPow (1 / 2) := rfl
  rw [p']
  have h1 := phiPow_mul_neg (1 / 2)
  linear_combination phiPow (1 / 2) * e - τ * h1

/-! ### Boundedness -/

private lemma fibSol_imag_axis (τ : ℂ) (y : ℝ) :
    s5 * fibSol τ (y * I) = phiPow (y * I) - ((1 + I * τ) / 2 * (Real.exp (Real.pi * y) : ℝ)
      + (1 - I * τ) / 2 * (Real.exp (-(Real.pi * y)) : ℝ)) * phiPow (-(y * I)) := by
  rw [s5_mul_fibSol]
  have h := cos_add_sin_eq ((1 + I * τ) / 2) ((1 - I * τ) / 2) (y * I)
  have e1 : -(Real.pi * I * (y * I) : ℂ) = ((Real.pi * y : ℝ) : ℂ) := by
    push_cast; linear_combination (-(Real.pi : ℂ) * y) * I_sq
  have e2 : (Real.pi * I * (y * I) : ℂ) = ((-(Real.pi * y) : ℝ) : ℂ) := by
    push_cast; linear_combination ((Real.pi : ℂ) * y) * I_sq
  rw [e1, e2, ← ofReal_exp, ← ofReal_exp] at h
  rw [h]
  linear_combination (-τ * sin (Real.pi * (y * I)) * phiPow (-(y * I))) * I_sq

private lemma norm_phiPow_imag (y : ℝ) : ‖phiPow (y * I)‖ = 1 ∧ ‖phiPow (-(y * I))‖ = 1 := by
  constructor <;> simp [norm_phiPow]

/-- Real-variable core: if `‖u e^{s} + v e^{-s}‖` is bounded for `s ≥ 0`, then `u = 0`. -/
private lemma coeff_zero {u v : ℂ} {M : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → ‖u * (Real.exp s : ℝ) + v * (Real.exp (-s) : ℝ)‖ ≤ M) : u = 0 := by
  by_contra hu
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  set K := (M + ‖v‖) / ‖u‖ with hK
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 le_rfl)
  have hK0 : 0 ≤ K := by positivity
  have h1 := h K hK0
  have h2 : ‖u‖ * Real.exp K ≤ M + ‖v‖ := by
    have e : u * (Real.exp K : ℝ) = (u * (Real.exp K : ℝ) + v * (Real.exp (-K) : ℝ))
        - v * (Real.exp (-K) : ℝ) := by ring
    have n1 : ‖u * (Real.exp K : ℝ)‖ = ‖u‖ * Real.exp K := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have n2 : ‖v * (Real.exp (-K) : ℝ)‖ ≤ ‖v‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
    rw [← n1, e]
    exact (norm_sub_le _ _).trans (add_le_add h1 n2)
  have h3 : K + 1 ≤ Real.exp K := Real.add_one_le_exp K
  have h4 : ‖u‖ * K = M + ‖v‖ := by rw [hK]; field_simp
  nlinarith

private lemma imag_bound {τ : ℂ} {M y : ℝ} (h : ‖fibSol τ (y * I)‖ ≤ M) :
    ‖(1 + I * τ) / 2 * (Real.exp (Real.pi * y) : ℝ)
      + (1 - I * τ) / 2 * (Real.exp (-(Real.pi * y)) : ℝ)‖ ≤ √5 * M + 1 := by
  set W := (1 + I * τ) / 2 * ((Real.exp (Real.pi * y) : ℝ) : ℂ)
      + (1 - I * τ) / 2 * ((Real.exp (-(Real.pi * y)) : ℝ) : ℂ) with hW
  obtain ⟨n1, n2⟩ := norm_phiPow_imag y
  have e : W * phiPow (-(y * I)) = phiPow (y * I) - s5 * fibSol τ (y * I) := by
    rw [fibSol_imag_axis, ← hW]; ring
  have : ‖W‖ = ‖phiPow (y * I) - s5 * fibSol τ (y * I)‖ := by rw [← e, norm_mul, n2, mul_one]
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [n1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 5)]

lemma tau_eq_I_of_bounded_upper {τ : ℂ} {M : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → ‖fibSol τ (y * I)‖ ≤ M) : τ = I := by
  have := coeff_zero (u := (1 + I * τ) / 2) (v := (1 - I * τ) / 2) (M := √5 * M + 1) (by
    intro s hs
    have := imag_bound (h (s / Real.pi) (by positivity))
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at this)
  linear_combination (-2 * I) * this + τ * I_sq

lemma tau_eq_neg_I_of_bounded_lower {τ : ℂ} {M : ℝ}
    (h : ∀ y : ℝ, y ≤ 0 → ‖fibSol τ (y * I)‖ ≤ M) : τ = -I := by
  have := coeff_zero (u := (1 - I * τ) / 2) (v := (1 + I * τ) / 2) (M := √5 * M + 1) (by
    intro s hs
    have := imag_bound (h (-(s / Real.pi)) (by
      have : 0 ≤ s / Real.pi := by positivity
      linarith))
    rw [mul_neg, mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, add_comm] at this
    exact this)
  linear_combination (2 * I) * this + τ * I_sq

/-- `fibSol I` is the golden-ratio formula with the branch `ψ^z = exp (iπz) φ^(-z)`. -/
theorem fibSol_I (z : ℂ) :
    fibSol I z = (phiPow z - exp (Real.pi * I * z) * phiPow (-z)) / s5 := by
  have e : (Real.pi * I * z : ℂ) = (Real.pi * z) * I := by ring
  rw [fibSol, e, exp_mul_I]; ring

/-- **Uniqueness of the principal-branch formula.** -/
theorem FibEntire.eq_fibSol_I {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F)
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hb : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → 0 ≤ z.im → ‖F z‖ ≤ M) : F = fibSol I := by
  obtain ⟨τ, rfl⟩ := hF.eq_fibSol hG h0 h1
  obtain ⟨M, hM⟩ := hb
  rw [tau_eq_I_of_bounded_upper fun y hy => hM (y * I) (by simp) (by simp) (by simpa using hy)]

/-- The formula with the principal branch does satisfy the boundedness condition. -/
theorem fibSol_I_bounded : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → 0 ≤ z.im →
    ‖fibSol I z‖ ≤ M := by
  refine ⟨Real.exp (L * 2) + 1, fun z h0 h2 hy => ?_⟩
  have h5 : 1 ≤ ‖s5‖ := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]; norm_num
  rw [fibSol_I, norm_div]
  refine (div_le_self (norm_nonneg _) h5).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_exp_pi_I, norm_phiPow, norm_phiPow, ← Real.exp_add]
  refine add_le_add (Real.exp_le_exp.2 (by nlinarith [L_pos])) (Real.exp_le_one_iff.2 ?_)
  simp only [neg_re]
  nlinarith [mul_nonneg Real.pi_pos.le hy, mul_nonneg L_pos.le h0]

/-- **No solution with the Fibonacci initial values is bounded on `0 ≤ Re z ≤ 2`.** -/
theorem FibEntire.not_bounded {F : ℂ → ℂ} (hF : FibEntire F) (h0 : F 0 = 0) (h1 : F 1 = 1) :
    ¬ ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hG : StripGrowth F := by
    refine stripGrowth_of_exp_pi (C := |M| + 1) (by positivity) fun z a b => ?_
    have : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    nlinarith [hM z a b, le_abs_self M, abs_nonneg M]
  obtain ⟨τ, rfl⟩ := hF.eq_fibSol hG h0 h1
  have a := tau_eq_I_of_bounded_upper (τ := τ) (M := M)
    fun y _ => hM (y * I) (by simp) (by simp)
  have b := tau_eq_neg_I_of_bounded_lower (τ := τ) (M := M)
    fun y _ => hM (y * I) (by simp) (by simp)
  have c : (2 : ℂ) * I = 0 := by linear_combination b - a
  simp at c

/-! ### The doubling formula -/

/-- The doubling formula `F(2z) = F(z) (F(z+1) + F(z-1))`, already at `z = 1/2`, forces a
non-real branch; conversely both branches satisfy it everywhere. -/
theorem fibSol_doubling_iff (τ : ℂ) :
    (∀ z, fibSol τ (2 * z) = fibSol τ z * (fibSol τ (z + 1) + fibSol τ (z - 1))) ↔
      τ = I ∨ τ = -I := by
  have lucas : ∀ z, fibSol τ (z + 1) + fibSol τ (z - 1)
      = phiPow z + (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z) := by
    intro z
    have b := s5_mul_fibSol τ (z + 1)
    have c := s5_mul_fibSol τ (z - 1)
    have e1 : -(z + 1) = -z + -1 := by ring
    have e2 : -(z - 1) = -z + 1 := by ring
    rw [cos_pi_add_one, sin_pi_add_one, e1, phiPow_add, phiPow_add, phiPow_one,
      phiPow_neg_one] at b
    rw [cos_pi_sub_one, sin_pi_sub_one, e2, sub_eq_add_neg z 1, phiPow_add, phiPow_add,
      phiPow_one, phiPow_neg_one, ← sub_eq_add_neg] at c
    refine mul_left_cancel₀ s5_ne ?_
    linear_combination b + c + (phiPow z
      + (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z)) * phi_sub_psi
  have dbl : ∀ z, s5 * (fibSol τ (2 * z) - fibSol τ z * (fibSol τ (z + 1) + fibSol τ (z - 1)))
      = (τ ^ 2 + 1) * sin (Real.pi * z) ^ 2 * phiPow (-z) ^ 2 := by
    intro z
    have a := s5_mul_fibSol τ z
    have d := s5_mul_fibSol τ (2 * z)
    have e1 : (2 * z : ℂ) = z + z := by ring
    have e2 : -(2 * z : ℂ) = -z + -z := by ring
    have e3 : (Real.pi * (2 * z) : ℂ) = 2 * (Real.pi * z) := by ring
    rw [e2, e3, cos_two_mul, sin_two_mul, phiPow_add, show phiPow (2 * z) = phiPow z * phiPow z by
      rw [e1, phiPow_add]] at d
    have t := sin_sq_add_cos_sq (Real.pi * z)
    rw [lucas]
    linear_combination d - (phiPow z
      + (cos (Real.pi * z) + τ * sin (Real.pi * z)) * phiPow (-z)) * a - phiPow (-z) ^ 2 * t
  constructor
  · intro h
    have := dbl (1 / 2)
    rw [h (1 / 2), sub_self, mul_zero, sin_half] at this
    have h2 : τ ^ 2 + 1 = 0 := by
      have hne := pow_ne_zero 2 (phiPow_ne (-(1 / 2)))
      rw [one_pow, mul_one] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hne
    have : (τ - I) * (τ + I) = 0 := by linear_combination h2 - I_sq
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · intro h z
    have h2 : τ ^ 2 + 1 = 0 := by
      rcases h with rfl | rfl
      · linear_combination I_sq
      · linear_combination I_sq
    have := dbl z
    rw [h2, zero_mul, zero_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left s5_ne)

/-! ### Conditions selecting `τ = 0` -/

/-- **Selection by symmetry**, without assuming reality: the Cassini expression is even. -/
theorem FibEntire.eq_fibSol_zero_of_even {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) (he : ∀ z, cassini F (-z) = cassini F z) : F = fibSol 0 := by
  obtain ⟨τ, rfl⟩ := hF.eq_fibSol hG h0 h1
  have h := he (1 / 2)
  rw [cassini_fibSol, cassini_fibSol, mul_neg, cos_neg, sin_neg, cos_half, sin_half] at h
  have : τ = 0 := by linear_combination (-1 / 2 : ℂ) * h
  rw [this]

theorem cassini_fibSol_zero_even (z : ℂ) : cassini (fibSol 0) (-z) = cassini (fibSol 0) z := by
  simp [cassini_fibSol]

lemma real_amplitude {t : ℝ}
    (h : |Real.cos (Real.arctan t) + t * Real.sin (Real.arctan t)| ≤ 1) : t = 0 := by
  rw [Real.cos_arctan, Real.sin_arctan] at h
  have hp : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : 1 / √(1 + t ^ 2) + t * (t / √(1 + t ^ 2)) = √(1 + t ^ 2) := by
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [e, abs_of_pos hp, Real.sqrt_le_iff] at h
  nlinarith [sq_nonneg t, h.2]

/-- Without reality, the bound `|cassini| ≤ 1` on `ℝ` leaves exactly the segment
`τ = i s`, `-1 ≤ s ≤ 1`, between the two complex branches. -/
theorem cassini_le_one_iff (τ : ℂ) :
    (∀ x : ℝ, ‖cassini (fibSol τ) x‖ ≤ 1) ↔ ∃ s : ℝ, |s| ≤ 1 ∧ τ = s * I := by
  have nsq : ∀ x : ℝ, ‖cassini (fibSol τ) x‖ ^ 2 = (Real.cos (Real.pi * x)
      + τ.re * Real.sin (Real.pi * x)) ^ 2 + (τ.im * Real.sin (Real.pi * x)) ^ 2 := by
    intro x
    rw [cassini_fibSol, ← normSq_eq_norm_sq, normSq_apply, ← ofReal_mul, ← ofReal_cos, ← ofReal_sin]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  constructor
  · intro h
    have hre : τ.re = 0 := by
      apply real_amplitude
      have h1 := nsq (Real.arctan τ.re / Real.pi)
      rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h1
      have h2 : ‖cassini (fibSol τ) ((Real.arctan τ.re / Real.pi : ℝ) : ℂ)‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (h _)
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg (τ.im * Real.sin (Real.arctan τ.re))]
    refine ⟨τ.im, ?_, ?_⟩
    · have h1 := nsq (1 / 2)
      rw [mul_one_div, Real.cos_pi_div_two, Real.sin_pi_div_two, hre] at h1
      have h2 : ‖cassini (fibSol τ) ((1 / 2 : ℝ) : ℂ)‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (h _)
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith
    · apply Complex.ext <;> simp [hre]
  · rintro ⟨s, hs, rfl⟩ x
    have h1 := nsq x
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
      add_zero, mul_im] at h1
    have hs' : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
    have : ‖cassini (fibSol (s * I)) x‖ ^ 2 ≤ 1 := by
      rw [h1]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg (Real.sin (Real.pi * x))]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

/-- **Selection by the Cassini inequality.** Among entire solutions with initial values `0, 1`,
growth `o(exp (2π |Im z|))` on the strip and real values on `ℝ`, the inequality
`|F(x+1) F(x-1) - F(x)^2| ≤ 1` for real `x` holds only for `fibSol 0`. -/
theorem FibEntire.eq_fibSol_zero_of_cassini {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) (hr : ∀ x : ℝ, (F x).im = 0)
    (hc : ∀ x : ℝ, ‖cassini F x‖ ≤ 1) : F = fibSol 0 := by
  obtain ⟨τ, rfl⟩ := hF.eq_fibSol hG h0 h1
  obtain ⟨t, rfl⟩ := real_param (by simpa using hr (1 / 2))
  obtain ⟨s, -, hs⟩ := (cassini_le_one_iff _).1 hc
  have : t = 0 := by simpa using congrArg re hs
  rw [this, ofReal_zero]

/-- **Selection by size at `-∞`.** The Fibonacci numbers satisfy `|F_n| φ^n → 1/√5` for
`n → -∞`; requiring that `F` is asymptotically no larger on the reals selects `fibSol 0`. -/
theorem FibEntire.eq_fibSol_zero_of_atBot {F : ℂ → ℂ} (hF : FibEntire F) (hG : StripGrowth F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) (hr : ∀ x : ℝ, (F x).im = 0)
    (hc : ∀ ε > 0, ∃ X : ℝ, ∀ x : ℝ, x ≤ X → ‖F x‖ * Real.exp (L * x) ≤ 1 / √5 + ε) :
    F = fibSol 0 := by
  obtain ⟨τ, rfl⟩ := hF.eq_fibSol hG h0 h1
  obtain ⟨t, rfl⟩ := real_param (by simpa using hr (1 / 2))
  suffices h : t = 0 by rw [h, ofReal_zero]
  apply real_amplitude
  have h5 : (0 : ℝ) < √5 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨X, hX⟩ := hc (ε / (2 * √5)) (by positivity)
  set x₀ := Real.arctan t / Real.pi with hx₀
  -- choose `x = x₀ - 2 n` far to the left
  obtain ⟨n, hn⟩ := exists_nat_ge (max ((x₀ - X) / 2) ((x₀ - Real.log (ε / 2) / (2 * L)) / 2))
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := (le_max_right _ _).trans hn
  set x : ℝ := x₀ - 2 * n with hx
  have hxX : x ≤ X := by linarith
  have hxl : Real.exp (2 * L * x) ≤ ε / 2 := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have : x ≤ Real.log (ε / 2) / (2 * L) := by linarith
    rw [le_div_iff₀ (by linarith [L_pos])] at this
    linarith
  have harg : Real.pi * x = Real.arctan t - n * (2 * Real.pi) := by
    rw [hx, hx₀]; field_simp
  have hval : fibSol t x = (((Real.exp (L * x) - (Real.cos (Real.arctan t)
      + t * Real.sin (Real.arctan t)) * Real.exp (L * -x)) / √5 : ℝ) : ℂ) := by
    have c1 : Real.cos (Real.pi * x) = Real.cos (Real.arctan t) := by
      rw [harg, Real.cos_sub_nat_mul_two_pi]
    have c2 : Real.sin (Real.pi * x) = Real.sin (Real.arctan t) := by
      rw [harg, Real.sin_sub_nat_mul_two_pi]
    rw [← c1, ← c2]
    simp only [fibSol, phiPow]; push_cast; rfl
  have h := hX x hxX
  set A := Real.cos (Real.arctan t) + t * Real.sin (Real.arctan t)
  have e1 : Real.exp (L * -x) * Real.exp (L * x) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (L * x) * Real.exp (L * x) = Real.exp (2 * L * x) := by
    rw [← Real.exp_add]; ring_nf
  have h' : |Real.exp (2 * L * x) - A| ≤ 1 + ε / 2 := by
    have : ‖fibSol t x‖ * Real.exp (L * x) = |Real.exp (2 * L * x) - A| / √5 := by
      rw [hval, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h5, div_mul_eq_mul_div]
      congr 1
      rw [← abs_of_pos (Real.exp_pos (L * x)), ← abs_mul, abs_of_pos (Real.exp_pos (L * x)), ← e2]
      congr 1
      linear_combination (-A) * e1
    rw [this, div_le_iff₀ h5] at h
    refine h.trans_eq ?_
    field_simp
  have hpos := Real.exp_pos (2 * L * x)
  rw [abs_le] at h' ⊢
  constructor <;> linarith [h'.1, h'.2]

/-- The conditions of the last two theorems do hold for `fibSol 0`. -/
theorem fibSol_zero_cassini_le (x : ℝ) : ‖cassini (fibSol 0) x‖ ≤ 1 :=
  (cassini_le_one_iff 0).2 ⟨0, by simp, by simp⟩ x

theorem fibSol_zero_atBot : ∀ ε > 0, ∃ X : ℝ, ∀ x : ℝ, x ≤ X →
    ‖fibSol 0 x‖ * Real.exp (L * x) ≤ 1 / √5 + ε := by
  intro ε hε
  have h5 : (1 : ℝ) ≤ √5 := by rw [Real.one_le_sqrt]; norm_num
  refine ⟨Real.log ε / (2 * L), fun x hx => ?_⟩
  have hx' : Real.exp (2 * L * x) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε]
    rw [le_div_iff₀ (by linarith [L_pos])] at hx
    linarith
  have hval : fibSol 0 x = (((Real.exp (L * x) - Real.cos (Real.pi * x) * Real.exp (L * -x)) / √5
      : ℝ) : ℂ) := by
    simp only [fibSol, phiPow, zero_mul, add_zero]; push_cast; rfl
  have e1 : Real.exp (L * -x) * Real.exp (L * x) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (L * x) * Real.exp (L * x) = Real.exp (2 * L * x) := by
    rw [← Real.exp_add]; ring_nf
  have : ‖fibSol 0 x‖ * Real.exp (L * x)
      = |Real.exp (2 * L * x) - Real.cos (Real.pi * x)| / √5 := by
    rw [hval, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le h5),
      div_mul_eq_mul_div]
    congr 1
    rw [← abs_of_pos (Real.exp_pos (L * x)), ← abs_mul, abs_of_pos (Real.exp_pos (L * x)), ← e2]
    congr 1
    linear_combination (-Real.cos (Real.pi * x)) * e1
  rw [this]
  have hc := abs_le.1 (Real.abs_cos_le_one (Real.pi * x))
  have hb : |Real.exp (2 * L * x) - Real.cos (Real.pi * x)| ≤ 1 + ε := by
    rw [abs_le]; constructor <;> linarith [Real.exp_pos (2 * L * x), hc.1, hc.2]
  calc _ ≤ (1 + ε) / √5 := by gcongr
    _ = 1 / √5 + ε / √5 := add_div _ _ _
    _ ≤ 1 / √5 + ε := by gcongr; exact div_le_self hε.le h5

end UniqueRecurrences

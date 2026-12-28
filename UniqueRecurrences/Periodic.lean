/-
# Periodic entire functions of restricted growth

A 1-periodic entire function `Q` which is `o(exp (2π |Im z|))` in the upper direction and
`o(exp (2π (m+1) |Im z|))` in the lower direction is a polynomial of degree at most `m` in
`exp (2π i z)`. These lemmas do not mention Fibonacci numbers and are meant for reuse.
-/
import Mathlib

open Complex Filter Topology Asymptotics

namespace UniqueRecurrences

/-- An entire function with `g q = o(|q|^(m+1))` at infinity is a polynomial of degree `≤ m`. -/
theorem entire_eq_sum_of_littleO {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℕ)
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ q : ℂ, R ≤ ‖q‖ → ‖g q‖ ≤ ε * ‖q‖ ^ (m + 1)) :
    ∃ a : ℕ → ℂ, ∀ q, g q = ∑ n ∈ Finset.range (m + 1), a n * q ^ n := by
  have hz : ∀ n, m + 1 ≤ n → iteratedDeriv n g 0 = 0 := by
    intro n hn
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R, hR⟩ := h (ε / n.factorial) (by positivity)
    set r := max R 1 with hr
    have hr1 : 1 ≤ r := le_max_right _ _
    have hr0 : 0 < r := by linarith
    have key := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (f := g) n hr0
      hg.diffContOnCl (C := ε / n.factorial * r ^ (m + 1)) (fun z hz => by
        have hz' : ‖z‖ = r := by simpa using hz
        simpa [hz'] using hR z (by rw [hz']; exact le_max_left _ _))
    have hpow : r ^ (m + 1) ≤ r ^ n := pow_le_pow_right₀ hr1 hn
    have hf : (0 : ℝ) < n.factorial := by positivity
    calc _ ≤ _ := key
      _ = ε * (r ^ (m + 1) / r ^ n) := by field_simp
      _ ≤ ε * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 hpow
      _ = 0 + ε := by ring
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0, fun q => ?_⟩
  have ht := Complex.hasSum_taylorSeries_of_entire hg 0 q
  have hs : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (q - 0) ^ n • iteratedDeriv n g 0)
      (∑ n ∈ Finset.range (m + 1), (n.factorial : ℂ)⁻¹ • (q - 0) ^ n • iteratedDeriv n g 0) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [hz n (by simpa using hn)]
  rw [ht.unique hs]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_eq_mul, sub_zero]
  ring

/-- A 1-periodic entire function with growth `o(exp (2π |Im z|))` upwards and
`o(exp (2π (m+1) |Im z|))` downwards is a polynomial of degree `≤ m` in `exp (2π i z)`. -/
theorem periodic_eq_sum_of_growth {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hper : ∀ z, Q (z + 1) = Q z) (m : ℕ)
    (top : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖Q z‖ ≤ ε * Real.exp (2 * Real.pi * z.im))
    (bot : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, Y ≤ -z.im →
      ‖Q z‖ ≤ ε * Real.exp (2 * Real.pi * (m + 1) * -z.im)) :
    ∃ a : ℕ → ℂ, ∀ z, Q z = ∑ n ∈ Finset.range (m + 1), a n * exp (2 * Real.pi * I * z) ^ n := by
  have hper' : Function.Periodic Q ((1 : ℝ) : ℂ) := fun z => by simpa using hper z
  set g := Function.Periodic.cuspFunction 1 Q with hgdef
  have hgQ : ∀ q ≠ 0, g q = Q (Function.Periodic.invQParam 1 q) := fun q hq =>
    Function.Periodic.cuspFunction_eq_of_ne_zero 1 Q hq
  have him : ∀ q : ℂ, 2 * Real.pi * (Function.Periodic.invQParam 1 q).im = -Real.log ‖q‖ := by
    intro q
    rw [Function.Periodic.im_invQParam]
    field_simp
  have hd : ∀ q ≠ 0, DifferentiableAt ℂ g q := by
    intro q hq
    rw [← Function.Periodic.qParam_right_inv (h := 1) one_ne_zero hq]
    exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper' (hQ _)
  have hinv : Tendsto (fun q : ℂ => ‖q⁻¹‖) (𝓝[≠] 0) atTop := by
    simpa [Function.comp_def] using (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ))
  have ho : (fun q => g q - g 0) =o[𝓝[≠] 0] fun q => (q - 0)⁻¹ := by
    simp only [sub_zero]
    refine IsLittleO.sub ?_ ((isLittleO_const_left).2 (Or.inr hinv))
    refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨Y, hY⟩ := top ε hε
    have hev := (Function.Periodic.invQParam_tendsto (h := 1) one_pos).eventually
      (tendsto_comap.eventually (eventually_ge_atTop Y))
    filter_upwards [hev, self_mem_nhdsWithin] with q h1 h2
    have hq : q ≠ 0 := h2
    rw [hgQ q hq]
    refine (hY _ h1).trans_eq ?_
    rw [him, Real.exp_neg, Real.exp_log (norm_pos_iff.2 hq), norm_inv]
  have hg : Differentiable ℂ g := by
    have := Complex.differentiableOn_update_limUnder_of_isLittleO (s := Set.univ) (c := 0) (f := g)
      univ_mem (fun q hq => (hd q (by simpa using hq)).differentiableWithinAt) ho
    rw [hgdef, ← Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne,
      Function.update_eq_self] at this
    exact differentiableOn_univ.1 this
  obtain ⟨a, ha⟩ := entire_eq_sum_of_littleO hg m (by
    intro ε hε
    obtain ⟨Y, hY⟩ := bot ε hε
    refine ⟨Real.exp (2 * Real.pi * Y), fun q hq => ?_⟩
    have hq0 : 0 < ‖q‖ := (Real.exp_pos _).trans_le hq
    have hl : 2 * Real.pi * Y ≤ Real.log ‖q‖ := (Real.le_log_iff_exp_le hq0).2 hq
    rw [hgQ q (norm_pos_iff.1 hq0)]
    have h1 := him q
    refine (hY _ ?_).trans_eq ?_
    · have : 2 * Real.pi * Y ≤ 2 * Real.pi * -(Function.Periodic.invQParam 1 q).im := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    · have h2 : 2 * Real.pi * (m + 1) * -(Function.Periodic.invQParam 1 q).im
          = ((m + 1 : ℕ) : ℝ) * Real.log ‖q‖ := by
        push_cast; linear_combination (-(m : ℝ) - 1) * h1
      rw [h2, Real.exp_natCast_mul, Real.exp_log hq0])
  refine ⟨a, fun z => ?_⟩
  rw [← Function.Periodic.eq_cuspFunction (h := 1) one_ne_zero hper' z, ← hgdef, ha]
  simp [Function.Periodic.qParam]

end UniqueRecurrences

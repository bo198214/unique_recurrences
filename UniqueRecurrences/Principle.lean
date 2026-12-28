/-
# The boundedness principle for recurrences on a half-plane

Two solutions of the same recurrence differ by a 1-periodic function: a quotient for
`F (z+1) = h z * F z`, a difference for `F (z+1) = F z + h z`. The periodic function is entire, and growth
`o(exp (2π |Im z|))` on one strip of width one makes it constant.

* `exists_entire_periodic`: a 1-periodic holomorphic function on a half-plane extends to an entire one;
* `mul_recurrence_unique`, `mul_recurrence_unique_of_bounded`: first-order linear recurrences;
* `mul_recurrence_not_unique`: if the reference solution decays like `exp (-2π |Im z|)`, then boundedness
  does not single it out;
* `add_recurrence_unique`: sums, with `bernoulli_unique` as an example;
* `two_pos_roots_unique`: second-order recurrences with two different positive characteristic roots,
  with `evenFib_unique` as an example;
* `Gamma_pow_unique`: `Γ^k` is singled out by boundedness for `k ≤ 4`.
-/
import UniqueRecurrences.Exponential
import UniqueRecurrences.Gamma
import Mathlib.NumberTheory.BernoulliPolynomials

open Complex Filter Topology Set

namespace UniqueRecurrences

/-- A holomorphic function on `Re z > σ` with `Q (z+1) = Q z` extends to an entire 1-periodic function. -/
theorem exists_entire_periodic {σ : ℝ} {Q : ℂ → ℂ} (hd : DifferentiableOn ℂ Q {z | σ < z.re})
    (h1 : ∀ z : ℂ, σ < z.re → Q (z + 1) = Q z) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ z, P (z + 1) = P z) ∧ ∀ z : ℂ, σ < z.re → P z = Q z := by
  have hn : ∀ (n : ℕ) (z : ℂ), σ < z.re → Q (z + n) = Q z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      have : σ < (z + n).re := by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        simp; linarith
      rw [Nat.cast_succ, ← add_assoc, h1 _ this, ih z hz]
  have hopen : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const continuous_re
  set N : ℂ → ℕ := fun z => ⌈σ - z.re⌉₊ + 1 with hN
  have hNp : ∀ z : ℂ, σ < (z + N z).re := by
    intro z
    have := Nat.le_ceil (σ - z.re)
    simp [hN]
    linarith
  have key : ∀ (z : ℂ) (n : ℕ), σ < (z + n).re → Q (z + N z) = Q (z + n) := by
    intro z n hz
    rw [← hn n _ (hNp z), ← hn (N z) _ hz]
    congr 1; ring
  refine ⟨fun z => Q (z + N z), fun z => ?_, fun z => ?_, fun z hz => hn _ z hz⟩
  · have hev : ∀ᶠ w in 𝓝 z, Q (w + N w) = Q (w + N z) := by
      have : IsOpen {w : ℂ | σ < (w + N z).re} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [this.mem_nhds (hNp z)] with w hw using key w _ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hmem : z + N z ∈ {z : ℂ | σ < z.re} := hNp z
    exact DifferentiableAt.comp (g := Q) (f := fun w : ℂ => w + (N z : ℂ)) z
      ((hd _ hmem).differentiableAt (hopen.mem_nhds hmem)) (differentiableAt_id.add_const _)
  · have h2 : σ < (z + (1 + N (z + 1) : ℕ)).re := by
      have := hNp (z + 1)
      push_cast
      rwa [← add_assoc]
    show Q (z + 1 + N (z + 1)) = Q (z + N z)
    rw [key z _ h2]
    push_cast
    rw [add_assoc]

/-- On a half-plane, a 1-periodic holomorphic function of growth `o(exp (2π |Im z|))` on one strip of
width one is constant. -/
theorem periodic_halfPlane_const {σ l : ℝ} (hl : σ < l) {Q : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Q {z | σ < z.re}) (h1 : ∀ z : ℂ, σ < z.re → Q (z + 1) = Q z)
    (hG : StripLittleO l (2 * Real.pi) Q) : ∃ c : ℂ, ∀ z : ℂ, σ < z.re → Q z = c := by
  obtain ⟨P, dP, pP, eP⟩ := exists_entire_periodic hd h1
  refine ⟨P 0, fun z hz => ?_⟩
  rw [← eP z hz]
  refine periodic_eq_const_of_strip dP pP l (fun ε hε => ?_) z 0
  obtain ⟨Y, hY⟩ := hG ε hε
  exact ⟨Y, fun w h0 h2 hy => by rw [eP w (hl.trans_le h0)]; exact hY w h0 h2 hy⟩

/-! ### First-order linear recurrences -/

section Mul

variable {σ l : ℝ} {h F G : ℂ → ℂ}

/-- **Boundedness principle, multiplicative form.** Let `G` be a zero-free solution of
`G (z+1) = h z * G z` on `Re z > σ`. A solution `F` with `F / G = o(exp (2π |Im z|))` on one strip of width one
is a constant multiple of `G`. -/
theorem mul_recurrence_unique (hl : σ < l)
    (dG : DifferentiableOn ℂ G {z | σ < z.re}) (rG : ∀ z : ℂ, σ < z.re → G (z + 1) = h z * G z)
    (G0 : ∀ z : ℂ, σ < z.re → G z ≠ 0)
    (dF : DifferentiableOn ℂ F {z | σ < z.re}) (rF : ∀ z : ℂ, σ < z.re → F (z + 1) = h z * F z)
    (hG : StripLittleO l (2 * Real.pi) fun z => F z / G z) :
    ∃ c : ℂ, ∀ z : ℂ, σ < z.re → F z = c * G z := by
  obtain ⟨c, hc⟩ := periodic_halfPlane_const hl (dF.div dG G0) (fun z hz => by
    have h1 := G0 (z + 1) (by simp; linarith)
    rw [rG z hz] at h1
    show F (z + 1) / G (z + 1) = F z / G z
    rw [rF z hz, rG z hz, mul_div_mul_left _ _ (left_ne_zero_of_mul h1)]) hG
  refine ⟨c, fun z hz => ?_⟩
  rw [← hc z hz]
  exact (div_mul_cancel₀ _ (G0 z hz)).symm

/-- If `F` is bounded on the strip, it is enough that `1 / G = o(exp (2π |Im z|))` there. -/
theorem mul_recurrence_unique_of_bounded (hl : σ < l)
    (dG : DifferentiableOn ℂ G {z | σ < z.re}) (rG : ∀ z : ℂ, σ < z.re → G (z + 1) = h z * G z)
    (G0 : ∀ z : ℂ, σ < z.re → G z ≠ 0)
    (dF : DifferentiableOn ℂ F {z | σ < z.re}) (rF : ∀ z : ℂ, σ < z.re → F (z + 1) = h z * F z)
    (hG : StripLittleO l (2 * Real.pi) fun z => (G z)⁻¹)
    {C : ℝ} (hF : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖F z‖ ≤ C) :
    ∃ c : ℂ, ∀ z : ℂ, σ < z.re → F z = c * G z := by
  refine mul_recurrence_unique hl dG rG G0 dF rF fun ε hε => ?_
  obtain ⟨Y, hY⟩ := hG (ε / (|C| + 1)) (by positivity)
  refine ⟨Y, fun z h0 h1 hy => ?_⟩
  simp only at hY ⊢
  rw [div_eq_mul_inv, norm_mul]
  calc _ ≤ (|C| + 1) * (ε / (|C| + 1) * Real.exp (2 * Real.pi * |z.im|)) :=
        mul_le_mul ((hF z h0 h1).trans (by linarith [le_abs_self C])) (hY z h0 h1 hy)
          (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- **Limit of the principle.** If `G = O(exp (-2π |Im z|))` on the strip, then `G (z) (1 + sin 2πz)` is a second
bounded solution, which agrees with `G` at the integers and is not a constant multiple of `G`. -/
theorem mul_recurrence_not_unique (rG : ∀ z : ℂ, σ < z.re → G (z + 1) = h z * G z)
    (G0 : ∀ z : ℂ, σ < z.re → G z ≠ 0) (dG : DifferentiableOn ℂ G {z | σ < z.re})
    {C : ℝ} (hG : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖G z‖ ≤ C * Real.exp (-(2 * Real.pi * |z.im|))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | σ < z.re} ∧ (∀ z : ℂ, σ < z.re → F (z + 1) = h z * F z) ∧
      (∀ n : ℤ, F n = G n) ∧ (∃ C', ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖F z‖ ≤ C') ∧
      ¬ ∃ c : ℂ, ∀ z : ℂ, σ < z.re → F z = c * G z := by
  have hsin : ∀ n : ℤ, sin (2 * Real.pi * n) = 0 := fun n => by
    rw [show (2 * Real.pi * n : ℂ) = ((2 * n : ℤ) : ℂ) * Real.pi by push_cast; ring]
    exact sin_int_mul_pi _
  refine ⟨fun z => G z * (1 + sin (2 * Real.pi * z)), ?_, fun z hz => ?_, fun n => ?_, ⟨2 * |C|, ?_⟩, ?_⟩
  · exact dG.mul (Differentiable.differentiableOn (by fun_prop))
  · show G (z + 1) * (1 + sin (2 * Real.pi * (z + 1))) = _
    rw [rG z hz, show (2 * Real.pi * (z + 1) : ℂ) = 2 * Real.pi * z + 2 * Real.pi by ring, sin_add_two_pi]
    ring
  · show G n * (1 + sin (2 * Real.pi * n)) = G n
    rw [hsin, add_zero, mul_one]
  · intro z h0 h1
    have h2 : ‖1 + sin (2 * Real.pi * z)‖ ≤ 2 * Real.exp (2 * Real.pi * |z.im|) := by
      have h3 := norm_sin_le (2 * Real.pi * z)
      have h4 : |(2 * Real.pi * z : ℂ).im| = 2 * Real.pi * |z.im| := by
        rw [show (2 * Real.pi * z : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
          im_ofReal_mul, abs_mul, abs_of_pos (by positivity)]
      rw [h4] at h3
      have h5 : 1 ≤ Real.exp (2 * Real.pi * |z.im|) := Real.one_le_exp (by positivity)
      calc _ ≤ ‖(1 : ℂ)‖ + _ := norm_add_le _ _
        _ ≤ _ := by rw [norm_one]; linarith
    rw [norm_mul]
    calc _ ≤ |C| * Real.exp (-(2 * Real.pi * |z.im|)) * (2 * Real.exp (2 * Real.pi * |z.im|)) := by
          refine mul_le_mul ((hG z h0 h1).trans ?_) h2 (norm_nonneg _) (by positivity)
          gcongr; exact le_abs_self C
      _ = 2 * |C| * (Real.exp (-(2 * Real.pi * |z.im|)) * Real.exp (2 * Real.pi * |z.im|)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := exists_int_gt σ
    have e1 := hc n (by simpa using hn)
    have e2 := hc (n + 1 / 4) (by simp; linarith)
    have g1 := G0 n (by simpa using hn)
    have g2 := G0 (n + 1 / 4) (by simp; linarith)
    have s2 : sin (2 * Real.pi * ((n : ℂ) + 1 / 4)) = 1 := by
      rw [show (2 * Real.pi * ((n : ℂ) + 1 / 4)) = Real.pi / 2 + n * (2 * Real.pi) by ring,
        sin_add_int_mul_two_pi, sin_pi_div_two]
    simp only [hsin, add_zero, mul_one] at e1
    simp only [s2] at e2
    have c1 : c = 1 := by
      have : (c - 1) * G n = 0 := by linear_combination -e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right g1)
    rw [c1] at e2
    exact g2 (by linear_combination e2)

end Mul

/-! ### Sums -/

/-- **Boundedness principle, additive form.** Two solutions of `F (z+1) = F z + h z` whose difference is
`o(exp (2π |Im z|))` on one strip of width one differ by a constant. -/
theorem add_recurrence_unique {σ l : ℝ} {h F G : ℂ → ℂ} (hl : σ < l)
    (dG : DifferentiableOn ℂ G {z | σ < z.re}) (rG : ∀ z : ℂ, σ < z.re → G (z + 1) = G z + h z)
    (dF : DifferentiableOn ℂ F {z | σ < z.re}) (rF : ∀ z : ℂ, σ < z.re → F (z + 1) = F z + h z)
    (hG : StripLittleO l (2 * Real.pi) fun z => F z - G z) :
    ∃ c : ℂ, ∀ z : ℂ, σ < z.re → F z = G z + c := by
  obtain ⟨c, hc⟩ := periodic_halfPlane_const hl (dF.sub dG) (fun z hz => by
    show F (z + 1) - G (z + 1) = F z - G z
    rw [rF z hz, rG z hz]; ring) hG
  exact ⟨c, fun z hz => by rw [← hc z hz]; simp⟩

/-- A polynomial is `o(exp (c |Im z|))` on every strip of width one, for `c > 0`. -/
theorem polynomial_stripLittleO (p : Polynomial ℂ) {l c : ℝ} (hc : 0 < c) :
    StripLittleO l c fun z => p.eval z := by
  -- reduce to a bound `C exp (c/2 |Im z|)` for each monomial
  suffices H : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, l ≤ z.re → z.re < l + 1 →
      ‖p.eval z‖ ≤ C * Real.exp (c / 2 * |z.im|) by
    obtain ⟨C, -, hC⟩ := H
    exact .of_bound (by linarith) hC
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, A0, hA⟩ := hp
    obtain ⟨B, B0, hB⟩ := hq
    refine ⟨A + B, by positivity, fun z h0 h1 => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA z h0 h1) (hB z h0 h1))
  | monomial n a =>
    set K := (c / 2) ^ n with hK
    have hK0 : 0 < K := by positivity
    refine ⟨‖a‖ * (n.factorial / K * Real.exp (c / 2 * (|l| + 1))), by positivity, fun z h0 h1 => ?_⟩
    have h2 : |z.re| ≤ |l| + 1 := abs_le.2 ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
    have h3 : ‖z‖ ≤ |l| + 1 + |z.im| := (norm_le_abs_re_add_abs_im z).trans (by linarith)
    have h4 := Real.pow_div_factorial_le_exp (c / 2 * ‖z‖) (by positivity) n
    have h5 : ‖z‖ ^ n ≤ n.factorial / K * Real.exp (c / 2 * ‖z‖) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀ hK0]
      linarith
    rw [Polynomial.eval_monomial, norm_mul, norm_pow, mul_assoc]
    gcongr
    refine h5.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith

/-- The Bernoulli polynomial `B_n`, evaluated at complex numbers. -/
noncomputable def bernoulliC (n : ℕ) (z : ℂ) : ℂ :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z

theorem bernoulliC_add_one (n : ℕ) (z : ℂ) :
    bernoulliC n (z + 1) = bernoulliC n z + n * z ^ (n - 1) := by
  have h := congrArg (fun p => (p.map (algebraMap ℚ ℂ)).eval z) (Polynomial.bernoulli_comp_one_add_X n)
  simpa [bernoulliC, Polynomial.map_comp, add_comm] using h

/-- **Power sums.** The Bernoulli polynomials are, up to a constant, the only entire solutions of
`F (z+1) = F z + n z^(n-1)` with growth `o(exp (2π |Im z|))` on a strip of width one. -/
theorem bernoulli_unique {n : ℕ} {l : ℝ} {F : ℂ → ℂ} (dF : Differentiable ℂ F)
    (rF : ∀ z, F (z + 1) = F z + n * z ^ (n - 1)) (hG : StripLittleO l (2 * Real.pi) F) (z : ℂ) :
    F z = bernoulliC n z + (F 0 - bernoulliC n 0) := by
  have dB : Differentiable ℂ (bernoulliC n) := Polynomial.differentiable _
  have hconst := periodic_eq_const_of_strip (P := fun z => F z - bernoulliC n z) (dF.sub dB)
    (fun z => by simp only [rF, bernoulliC_add_one]; ring) l (fun ε hε => by
      obtain ⟨Y, hY⟩ := hG (ε / 2) (by positivity)
      obtain ⟨Y', hY'⟩ := polynomial_stripLittleO ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ))
        (l := l) (c := 2 * Real.pi) (by positivity) (ε / 2) (by positivity)
      refine ⟨max Y Y', fun z h0 h1 hy => (norm_sub_le _ _).trans ?_⟩
      have a := hY z h0 h1 ((le_max_left _ _).trans hy)
      have b := hY' z h0 h1 ((le_max_right _ _).trans hy)
      have b' : ‖bernoulliC n z‖ ≤ ε / 2 * Real.exp (2 * Real.pi * |z.im|) := b
      linarith) z 0
  linear_combination hconst

/-! ### Second order with positive characteristic roots -/

/-- A solution of `U (z+1) = a U z`, `a > 0`, of growth `o(exp (2π |Im z|))` is `U 0 * a^z`. -/
theorem ExpEntire.eq_mul_cpow_of_pos {a : ℝ} (ha : 0 < a) {U : ℂ → ℂ} (hU : ExpEntire a U) {l : ℝ}
    (hG : StripLittleO l (2 * Real.pi) U) (z : ℂ) : U z = U 0 * (a : ℂ) ^ z := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have him : (log (a : ℂ)).im = 0 := by rw [log_im, arg_ofReal_of_nonneg ha.le]
  have hU' : ExpEntire (exp (log a)) U := by rwa [exp_log ha']
  obtain ⟨P, dP, pP, eP, eF⟩ := hU'.exists_periodic
  have hc : P z = P 0 := by
    refine periodic_eq_const_of_strip dP pP l (fun ε hε => ?_) z 0
    set K := Real.exp (|(-log (a : ℂ)).re| * (|l| + 1)) with hK
    have hK0 : 0 < K := Real.exp_pos _
    obtain ⟨Y, hY⟩ := hG (ε / K) (by positivity)
    refine ⟨Y, fun w w0 w1 hw => ?_⟩
    have h2 := norm_exp_mul_le (-log (a : ℂ)) w0 w1
    rw [neg_im, him, neg_zero, abs_zero, zero_mul, Real.exp_zero, mul_one] at h2
    rw [eP, norm_mul]
    calc _ ≤ ε / K * Real.exp (2 * Real.pi * |w.im|) * K :=
        mul_le_mul (hY w w0 w1 hw) h2 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h0 : P 0 = U 0 := by rw [eP]; simp
  rw [eF, hc, h0, cpow_def_of_ne_zero ha']

/-- **Two positive roots.** For `a ≠ b` positive, an entire solution of
`F (z+2) = (a+b) F (z+1) - a b F z` with growth `o(exp (2π |Im z|))` on the strip `0 ≤ Re z < 2` is
`A a^z + B b^z`, with `A`, `B` determined by `F 0` and `F 1`. -/
theorem two_pos_roots_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {F : ℂ → ℂ}
    (dF : Differentiable ℂ F) (rF : ∀ z, F (z + 2) = (a + b) * F (z + 1) - a * b * F z)
    (hG : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re < 2 → Y ≤ |z.im| →
      ‖F z‖ ≤ ε * Real.exp (2 * Real.pi * |z.im|)) (z : ℂ) :
    F z = ((F 1 - b * F 0) * (a : ℂ) ^ z - (F 1 - a * F 0) * (b : ℂ) ^ z) / (a - b) := by
  have main : ∀ {c d : ℝ}, 0 < c → 0 < d →
      (∀ z, F (z + 2) = (c + d) * F (z + 1) - c * d * F z) →
      F (z + 1) - d * F z = (F 1 - d * F 0) * (c : ℂ) ^ z := by
    intro c d hc hd r
    have hU : ExpEntire c fun z => F (z + 1) - d * F z := by
      refine ⟨by fun_prop, fun z => ?_⟩
      simp only [show z + 1 + 1 = z + 2 by ring, r]; ring
    have := hU.eq_mul_cpow_of_pos hc (l := 0) (fun ε hε => by
      obtain ⟨Y, hY⟩ := hG (ε / (1 + d)) (by positivity)
      refine ⟨Y, fun w h0 h1 hy => (norm_sub_le _ _).trans ?_⟩
      have e1 := hY (w + 1) (by simp; linarith) (by simp; linarith) (by simpa using hy)
      have e2 := hY w h0 (by linarith) hy
      have e3 : (w + 1).im = w.im := by simp
      rw [e3] at e1
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd.le]
      calc _ ≤ ε / (1 + d) * Real.exp (2 * Real.pi * |w.im|)
            + d * (ε / (1 + d) * Real.exp (2 * Real.pi * |w.im|)) := by gcongr
        _ = _ := by field_simp) z
    simpa using this
  have h1 := main ha hb rF
  have h2 := main hb ha (fun z => by rw [rF z]; ring)
  have hne : (a : ℂ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  rw [eq_div_iff hne]
  linear_combination h1 - h2

/-- **The even-indexed Fibonacci numbers.** The recurrence `F (z+2) = 3 F (z+1) - F z` with `F 0 = 0`, `F 1 = 1`
has exactly one bounded extension from the strip `0 ≤ Re z < 2`, the golden-ratio formula for `F_{2z}`. -/
theorem evenFib_unique {F : ℂ → ℂ} (dF : Differentiable ℂ F)
    (rF : ∀ z, F (z + 2) = 3 * F (z + 1) - F z) (h0 : F 0 = 0) (h1 : F 1 = 1) {C : ℝ}
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C) (z : ℂ) :
    F z = (((Real.goldenRatio ^ 2 : ℝ) : ℂ) ^ z - ((Real.goldenConj ^ 2 : ℝ) : ℂ) ^ z) / (√5 : ℝ) := by
  have s1 : Real.goldenRatio ^ 2 + Real.goldenConj ^ 2 = 3 := by
    rw [Real.goldenRatio_sq, Real.goldenConj_sq]; linarith [Real.goldenRatio_add_goldenConj]
  have s2 : Real.goldenRatio ^ 2 * Real.goldenConj ^ 2 = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  have s3 : Real.goldenRatio ^ 2 - Real.goldenConj ^ 2 = √5 := by
    rw [Real.goldenRatio_sq, Real.goldenConj_sq]; linarith [Real.goldenRatio_sub_goldenConj]
  have c1 : ((Real.goldenRatio ^ 2 : ℝ) : ℂ) + ((Real.goldenConj ^ 2 : ℝ) : ℂ) = 3 := by
    rw [← ofReal_add, s1]; norm_num
  have c2 : ((Real.goldenRatio ^ 2 : ℝ) : ℂ) * ((Real.goldenConj ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, s2]; norm_num
  have h5 : (0 : ℝ) < √5 := by positivity
  have := two_pos_roots_unique (a := Real.goldenRatio ^ 2) (b := Real.goldenConj ^ 2)
    (pow_pos Real.goldenRatio_pos 2) (by have := Real.goldenConj_ne_zero; positivity)
    (fun h => by rw [h, sub_self] at s3; exact h5.ne s3) dF
    (fun z => by rw [rF, c1, c2, one_mul]) (fun ε hε => by
      have hpi := Real.pi_pos
      refine ⟨|C| / ε, fun w w0 w1 hw => (hb w w0 w1).trans ?_⟩
      rw [div_le_iff₀' hε] at hw
      refine ((le_abs_self C).trans hw).trans ?_
      gcongr
      nlinarith [Real.add_one_le_exp (2 * Real.pi * |w.im|), abs_nonneg w.im, Real.pi_gt_three]) z
  rw [this, h0, h1, ← ofReal_sub, s3]
  simp

/-! ### Powers of the Gamma function -/

/-- **Powers of the factorial.** For `k ≤ 4`, a holomorphic solution of `F (z+1) = z^k F z`, `F 1 = 1`, on the right
half-plane which is bounded on `1 ≤ Re z < 2` is `Γ^k`. -/
theorem Gamma_pow_unique {k : ℕ} (hk : k ≤ 4) {F : ℂ → ℂ}
    (dF : DifferentiableOn ℂ F {z | 0 < z.re}) (rF : ∀ z : ℂ, 0 < z.re → F (z + 1) = z ^ k * F z)
    (h1 : F 1 = 1) {C : ℝ} (hF : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C) {z : ℂ} (hz : 0 < z.re) :
    F z = Gamma z ^ k := by
  have hpi := Real.pi_pos
  have G0 : ∀ z : ℂ, 0 < z.re → Gamma z ^ k ≠ 0 := fun z hz => pow_ne_zero _ (Gamma_ne_zero_of_re_pos hz)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hF 1 (by simp) (by simp))
  obtain ⟨P, dP, pP, eP⟩ := exists_entire_periodic (σ := 0) (Q := fun z => F z / Gamma z ^ k)
    (dF.div (gammaSol_Gamma.diff.pow k) G0) (fun z hz => by
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      show F (z + 1) / Gamma (z + 1) ^ k = _
      rw [rF z hz, Gamma_add_one z hz0, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hz0)])
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le
  have hc := periodic_eq_const_of_line dP pP (l := 1) (c := k * Real.pi) (C := C * B ^ k)
    (fun w w0 w1 => by
      have w1 : w.re < 2 := by linarith
      rw [eP w (by linarith), norm_div, norm_pow, div_eq_mul_inv, ← inv_pow, ← norm_inv]
      calc _ ≤ C * (B * Real.exp (Real.pi * |w.im|)) ^ k := by
            gcongr
            · exact hF w w0 w1
            · exact hB w w0 w1.le
        _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf)
    1 (fun ε hε => by
      refine ⟨max 1 (C / ε), fun y hy => ?_⟩
      have y1 : 1 ≤ |y| := (le_max_left _ _).trans hy
      have y2 : C ≤ ε * |y| := by
        have := (le_max_right _ _).trans hy
        rwa [div_le_iff₀' hε] at this
      have hre : 0 < (((1 : ℝ) : ℂ) + y * I).re := by simp
      rw [eP _ hre, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hre)) _)]
      have hg := sqrt_le_norm_Gamma_line y
      rw [ofReal_one]
      set g := ‖Gamma (1 + y * I)‖ with hgdef
      set E := Real.exp (Real.pi / 2 * |y|) with hE
      have hs1 : 1 ≤ √|y| := Real.one_le_sqrt.2 y1
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have hF' := hF (1 + y * I) (by simp) (by simp)
      have hE4 : E ^ 4 = Real.exp (2 * Real.pi * |y|) := by
        rw [hE, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have hEy : |y| ≤ E := by
        nlinarith [Real.add_one_le_exp (Real.pi / 2 * |y|), Real.pi_gt_three]
      have key : |y| ≤ E ^ 4 * g ^ k := by
        obtain ⟨m, hm4⟩ : ∃ m, 4 = k + m := ⟨4 - k, by omega⟩
        have e : E ^ (k + m) * g ^ k = E ^ m * (E * g) ^ k := by rw [pow_add, mul_pow]; ring
        rw [hm4, e]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have : k = 4 := by omega
          subst this
          have h4 : √|y| ^ 4 = |y| * |y| := by
            rw [show √|y| ^ 4 = (√|y| ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg y)]; ring
          calc |y| ≤ |y| * |y| := le_mul_of_one_le_left (abs_nonneg y) y1
            _ = √|y| ^ 4 := h4.symm
            _ ≤ (E * g) ^ 4 := by gcongr
            _ = _ := by simp
        · calc |y| ≤ E := hEy
            _ ≤ E ^ m := le_self_pow₀ hE1 hm.ne'
            _ ≤ E ^ m * (E * g) ^ k :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hs1.trans hg))
      rw [← hE4]
      calc _ ≤ C := hF'
        _ ≤ ε * |y| := y2
        _ ≤ ε * (E ^ 4 * g ^ k) := by gcongr
        _ = _ := by ring)
  have hP := eP z hz
  have hP1 := eP 1 (by simp)
  simp only [Gamma_one, one_pow, h1, div_one] at hP1
  rw [hc z 1, hP1] at hP
  exact ((div_eq_one_iff_eq (G0 z hz)).1 hP.symm)

end UniqueRecurrences

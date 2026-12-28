/-
# Periodic entire functions controlled on one vertical strip of width one

Because of periodicity it is enough to know the growth on a half-open strip `l ≤ Re z < l + 1`.
The main statement for reuse is `periodic_eq_const_of_strip`: a 1-periodic entire function which is
`o(exp (2π |Im z|))` on such a strip is constant.
-/
import UniqueRecurrences.Periodic

open Complex

namespace UniqueRecurrences

/-- `F z = o(exp (c |Im z|))` as `|Im z| → ∞`, uniformly on the strip `l ≤ Re z < l + 1`. -/
def StripLittleO (l c : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → Y ≤ |z.im| →
    ‖F z‖ ≤ ε * Real.exp (c * |z.im|)

/-- A bound `C exp (c' |Im z|)` with `c' < c` gives `o(exp (c |Im z|))`. -/
theorem StripLittleO.of_bound {l c c' C : ℝ} {F : ℂ → ℂ} (hc : c' < c)
    (h : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖F z‖ ≤ C * Real.exp (c' * |z.im|)) :
    StripLittleO l c F := by
  intro ε hε
  have hd : 0 < c - c' := sub_pos.2 hc
  refine ⟨Real.log ((|C| + 1) / ε) / (c - c'), fun z h0 h1 hy => (h z h0 h1).trans ?_⟩
  have h2 : (|C| + 1) / ε ≤ Real.exp ((c - c') * |z.im|) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rwa [div_le_iff₀' hd] at hy
  rw [div_le_iff₀' hε] at h2
  have e : c * |z.im| = (c - c') * |z.im| + c' * |z.im| := by ring
  rw [e, Real.exp_add, ← mul_assoc]
  gcongr
  linarith [le_abs_self C]

/-- A function bounded on the strip is `o(exp (c |Im z|))` for every `c > 0`. -/
theorem StripLittleO.of_bounded {l c C : ℝ} {F : ℂ → ℂ} (hc : 0 < c)
    (h : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖F z‖ ≤ C) : StripLittleO l c F :=
  .of_bound (c' := 0) (C := C) hc (by simpa using h)

theorem StripLittleO.mono {l c c' : ℝ} {F : ℂ → ℂ} (h : StripLittleO l c' F) (hc : c' ≤ c) :
    StripLittleO l c F := by
  intro ε hε
  obtain ⟨Y, hY⟩ := h ε hε
  refine ⟨Y, fun z h0 h1 hy => (hY z h0 h1 hy).trans ?_⟩
  gcongr

/-- Translate `z` by an integer into the strip `l ≤ Re z < l + 1`. -/
lemma exists_int_mem_strip (l : ℝ) (z : ℂ) :
    ∃ n : ℤ, l ≤ (z - n).re ∧ (z - n).re < l + 1 ∧ (z - n).im = z.im := by
  refine ⟨⌊z.re - l⌋, ?_, ?_, by simp⟩
  · have := Int.floor_le (z.re - l)
    simp only [sub_re, intCast_re]; linarith
  · have := Int.lt_floor_add_one (z.re - l)
    simp only [sub_re, intCast_re]; linarith

/-- Version of `periodic_eq_sum_of_growth` with hypotheses on one strip only: growth
`o(exp (2π |Im z|))` upwards and `o(exp (2π (m+1) |Im z|))` downwards. -/
theorem periodic_eq_sum_of_strip {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hper : ∀ z, P (z + 1) = P z) (l : ℝ) (m : ℕ)
    (top : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → Y ≤ z.im →
      ‖P z‖ ≤ ε * Real.exp (2 * Real.pi * z.im))
    (bot : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → Y ≤ -z.im →
      ‖P z‖ ≤ ε * Real.exp (2 * Real.pi * (m + 1) * -z.im)) :
    ∃ a : ℕ → ℂ, ∀ z, P z = ∑ n ∈ Finset.range (m + 1), a n * exp (2 * Real.pi * I * z) ^ n := by
  have shift : ∀ z (n : ℤ), P (z - n) = P z := fun z n => by
    simpa using Function.Periodic.sub_int_mul_eq (f := P) (c := 1) hper n
  refine periodic_eq_sum_of_growth hP hper m (fun ε hε => ?_) (fun ε hε => ?_)
  · obtain ⟨Y, hY⟩ := top ε hε
    refine ⟨Y, fun z hz => ?_⟩
    obtain ⟨n, h0, h1, h2⟩ := exists_int_mem_strip l z
    have := hY (z - n) h0 h1 (by rwa [h2])
    rwa [shift, h2] at this
  · obtain ⟨Y, hY⟩ := bot ε hε
    refine ⟨Y, fun z hz => ?_⟩
    obtain ⟨n, h0, h1, h2⟩ := exists_int_mem_strip l z
    have := hY (z - n) h0 h1 (by rwa [h2])
    rwa [shift, h2] at this

/-- **Shared lemma.** A 1-periodic entire function which is `o(exp (2π |Im z|))` on a strip
`l ≤ Re z < l + 1` is constant. -/
theorem periodic_eq_const_of_strip {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hper : ∀ z, P (z + 1) = P z) (l : ℝ) (h : StripLittleO l (2 * Real.pi) P) (z w : ℂ) :
    P z = P w := by
  obtain ⟨a, ha⟩ := periodic_eq_sum_of_strip hP hper l 0
    (fun ε hε => by
      obtain ⟨Y, hY⟩ := h ε hε
      refine ⟨max Y 0, fun z h0 h1 hy => ?_⟩
      have hi : 0 ≤ z.im := (le_max_right _ _).trans hy
      simpa [abs_of_nonneg hi] using
        hY z h0 h1 (by rw [abs_of_nonneg hi]; exact (le_max_left _ _).trans hy))
    (fun ε hε => by
      obtain ⟨Y, hY⟩ := h ε hε
      refine ⟨max Y 0, fun z h0 h1 hy => ?_⟩
      have hi : z.im ≤ 0 := by linarith [(le_max_right Y 0).trans hy]
      simpa [abs_of_nonpos hi] using
        hY z h0 h1 (by rw [abs_of_nonpos hi]; exact (le_max_left _ _).trans hy))
  simp [ha z, ha w]

end UniqueRecurrences

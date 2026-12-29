import JepaIsotropy.GaussianTools

/-!
# A variational lower bound for Gaussian integrals

The value of a bilinear form at one point is controlled by a truncated exponential Gaussian integral
that does not depend on the point.  This replaces a covering argument in the proof of the
effective-rank inequality.
-/

namespace JepaIsotropy

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a symmetric set, `∫ exp ⟨w, x⟩` is at least the measure of the set. -/
lemma measure_le_lintegral_exp {S : Set E} (hS : MeasurableSet S) (hsym : ∀ x ∈ S, -x ∈ S)
    (w : E) : stdGaussian E S ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪w, x⟫) ∂(stdGaussian E) := by
  have hm : ∀ w : E, Measurable fun x : E => ENNReal.ofReal (Real.exp ⟪w, x⟫) := fun w => by
    fun_prop
  have h1 : ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪-w, x⟫) ∂(stdGaussian E)
      = ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪w, x⟫) ∂(stdGaussian E) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS]
    conv_rhs => rw [← map_neg_stdGaussian (E := E)]
    rw [lintegral_map ((hm w).indicator hS) measurable_neg]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsym x hx), inner_neg_left,
        inner_neg_right]
    · have hx' : -x ∉ S := fun h => hx (by simpa using hsym _ h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have h2 : 2 * stdGaussian E S
      ≤ 2 * ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪w, x⟫) ∂(stdGaussian E) := by
    calc 2 * stdGaussian E S = ∫⁻ _ in S, 2 ∂(stdGaussian E) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ⟪w, x⟫) + ENNReal.ofReal (Real.exp ⟪-w, x⟫))
            ∂(stdGaussian E) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inner_neg_left]
          have a1 := Real.add_one_le_exp ⟪w, x⟫
          have a2 := Real.add_one_le_exp (-⟪w, x⟫)
          linarith
      _ = _ := by rw [lintegral_add_left (hm w), h1, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- `exp (⟨w, a⟩ - ‖a‖² / 2) γ(S) ≤ ∫_A exp ⟨w, x⟩ dγ(x)` if `S` is symmetric and `a + S ⊆ A`. -/
lemma exp_mul_measure_le {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hsym : ∀ x ∈ S, -x ∈ S) (a w : E) (h : ∀ x ∈ S, a + x ∈ A) :
    ENNReal.ofReal (Real.exp (⟪w, a⟫ - ‖a‖ ^ 2 / 2)) * stdGaussian E S
      ≤ ∫⁻ x in A, ENNReal.ofReal (Real.exp ⟪w, x⟫) ∂(stdGaussian E) := by
  set f : E → ℝ≥0∞ := A.indicator fun x =>
    ENNReal.ofReal (Real.exp (⟪w, x⟫ - ⟪a, x⟫ + ‖a‖ ^ 2 / 2)) with hf
  have hfm : Measurable f := Measurable.indicator (by fun_prop) hA
  have e1 : ∫⁻ x in A, ENNReal.ofReal (Real.exp ⟪w, x⟫) ∂(stdGaussian E)
      = ∫⁻ x, f (a + x) ∂(stdGaussian E) := by
    rw [lintegral_shift a hfm, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [hf, Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (tilt_pos a x).le,
        tilt, ← Real.exp_add]
      congr 2
      ring
    · rw [hf, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [e1]
  calc _ ≤ ENNReal.ofReal (Real.exp (⟪w, a⟫ - ‖a‖ ^ 2 / 2))
        * ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪w - a, x⟫) ∂(stdGaussian E) :=
        mul_le_mul_right (measure_le_lintegral_exp hS hsym _) _
    _ = ∫⁻ x in S, ENNReal.ofReal (Real.exp (⟪w, a⟫ - ‖a‖ ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ⟪w - a, x⟫) ∂(stdGaussian E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x, S.indicator (fun x => ENNReal.ofReal (Real.exp (⟪w, a⟫ - ‖a‖ ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ⟪w - a, x⟫)) x ∂(stdGaussian E) :=
        (lintegral_indicator hS _).symm
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, hf, Set.indicator_of_mem (h x hx),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine le_of_eq ?_
          congr 2
          rw [inner_add_right, inner_add_right, inner_sub_left, real_inner_self_eq_norm_sq]
          ring
        · rw [Set.indicator_of_notMem hx]
          exact zero_le

/-- The bilinear form of `exp_mul_measure_le`. -/
lemma exp_mul_measure_le₂ {A S : Set E} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hsym : ∀ x ∈ S, -x ∈ S) (a a' : E) (h : ∀ x ∈ S, a + x ∈ A) (h' : ∀ x ∈ S, a' + x ∈ A)
    (b : E → E → ℝ) (b1 : ∀ y, ∃ w, ∀ x, b x y = ⟪w, x⟫) (b2 : ∀ x, ∃ w, ∀ y, b x y = ⟪w, y⟫) :
    ENNReal.ofReal (Real.exp (b a a' - ‖a‖ ^ 2 / 2 - ‖a'‖ ^ 2 / 2))
        * (stdGaussian E S * stdGaussian E S)
      ≤ ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (Real.exp (b x y)) ∂(stdGaussian E)
          ∂(stdGaussian E) := by
  obtain ⟨w', hw'⟩ := b2 a
  have hfin : ENNReal.ofReal (Real.exp (-‖a‖ ^ 2 / 2)) * stdGaussian E S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  calc _ = ENNReal.ofReal (Real.exp (-‖a‖ ^ 2 / 2)) * stdGaussian E S
        * (ENNReal.ofReal (Real.exp (⟪w', a'⟫ - ‖a'‖ ^ 2 / 2)) * stdGaussian E S) := by
        rw [show Real.exp (b a a' - ‖a‖ ^ 2 / 2 - ‖a'‖ ^ 2 / 2)
          = Real.exp (-‖a‖ ^ 2 / 2) * Real.exp (⟪w', a'⟫ - ‖a'‖ ^ 2 / 2) by
            rw [← Real.exp_add, hw']; congr 1; ring, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-‖a‖ ^ 2 / 2)) * stdGaussian E S
        * ∫⁻ y in A, ENNReal.ofReal (Real.exp ⟪w', y⟫) ∂(stdGaussian E) :=
        mul_le_mul_right (exp_mul_measure_le hA hS hsym a' w' h') _
    _ = ∫⁻ y in A, ENNReal.ofReal (Real.exp (-‖a‖ ^ 2 / 2)) * stdGaussian E S
        * ENNReal.ofReal (Real.exp ⟪w', y⟫) ∂(stdGaussian E) := by
        rw [lintegral_const_mul' _ _ hfin]
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        obtain ⟨w, hw⟩ := b1 y
        have h1 := exp_mul_measure_le hA hS hsym a w h
        simp only [hw]
        refine le_trans (le_of_eq ?_) h1
        rw [← hw a, hw' y, show ⟪w', y⟫ - ‖a‖ ^ 2 / 2 = -‖a‖ ^ 2 / 2 + ⟪w', y⟫ by ring,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

end JepaIsotropy

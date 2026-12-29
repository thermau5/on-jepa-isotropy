import Mathlib

/-!
# Exponential moments of products of sub-Gaussian variables

A centred product of two sub-Gaussian variables has a sub-exponential moment generating function.
The variables may be dependent.
-/

namespace JepaIsotropy

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `E exp(g² / 4)` for a standard Gaussian `g`. -/
noncomputable def sqConst : ℝ :=
  (∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 4)) ∂(gaussianReal 0 1)).toReal

lemma lintegral_exp_sq_gaussian :
    ∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 4)) ∂(gaussianReal 0 1) = ENNReal.ofReal sqConst := by
  rw [sqConst, ENNReal.ofReal_toReal]
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have h := ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul
    (√(2 * Real.pi))⁻¹).lintegral_lt_top
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h)
  rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  · simp
  · congr 1
    push_cast
    ring

lemma sqConst_nonneg : 0 ≤ sqConst := ENNReal.toReal_nonneg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {c c' : ℝ≥0} {τ : ℝ}

/-- `E exp(X² / (4 τ))` is bounded for a sub-Gaussian `X` with proxy at most `τ`. -/
lemma lintegral_exp_sq_le [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ) (hτ : 0 < τ)
    (hc : c ≤ τ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (4 * τ))) ∂μ ≤ ENNReal.ofReal sqConst := by
  set t := (√(2 * τ))⁻¹ with ht
  have ht2 : t ^ 2 = 1 / (2 * τ) := by
    rw [ht, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have e1 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2 / (4 * τ)))
      = ∫⁻ g, ENNReal.ofReal (Real.exp (t * x * g)) ∂(gaussianReal 0 1) := by
    intro x
    have h1 := mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) (t * x)
    have h2 : Integrable (fun g => Real.exp (t * x * g)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal _
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rw [mgf] at h1
    simp only [id] at h1
    rw [h1]
    congr 2
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, ht2]
    field_simp
    ring
  simp only [e1]
  have hXm := hX.aemeasurable
  rw [lintegral_lintegral_swap, ← lintegral_exp_sq_gaussian]
  · refine lintegral_mono fun g => ?_
    have h2 := hX.integrable_exp_mul (t * g)
    have e2 : ∀ ω, t * X ω * g = t * g * X ω := fun ω => by ring
    simp only [e2]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (t * g)).trans (Real.exp_le_exp.2 ?_))
    rw [mul_pow, ht2, show (c : ℝ) * (1 / (2 * τ) * g ^ 2) / 2 = (c / τ) * (g ^ 2 / 4) by
      field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hτ).2 hc)
  · have h3 : AEMeasurable (fun z : Ω × ℝ => X z.1) (μ.prod (gaussianReal 0 1)) :=
      hXm.comp_fst
    exact (Real.measurable_exp.comp_aemeasurable
      ((h3.const_mul t).mul measurable_snd.aemeasurable)).ennreal_ofReal

lemma integrable_exp_sq [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ) (hτ : 0 < τ)
    (hc : c ≤ τ) : Integrable (fun ω => Real.exp (X ω ^ 2 / (4 * τ))) μ := by
  refine ⟨(Real.measurable_exp.comp_aemeasurable
    ((hX.aemeasurable.pow_const 2).div_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact (lintegral_exp_sq_le hX hτ hc).trans_lt ENNReal.ofReal_lt_top

lemma integral_exp_sq_le [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ) (hτ : 0 < τ)
    (hc : c ≤ τ) : ∫ ω, Real.exp (X ω ^ 2 / (4 * τ)) ∂μ ≤ sqConst := by
  rw [← ENNReal.ofReal_le_ofReal_iff sqConst_nonneg, ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_sq hX hτ hc) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact lintegral_exp_sq_le hX hτ hc

lemma exp_le_quadratic (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have e : Complex.exp x - ∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ)
      = ((Real.exp x - (1 + x) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [le_abs_self (Real.exp x - (1 + x))]

/-- The pointwise bound behind `mgf_centred_prod_le`. -/
lemma exp_centred_prod_le {x y m r : ℝ} (hτ : 0 < τ) (hm : |m| ≤ τ) (hr : |r| * (8 * τ) ≤ 1) :
    Real.exp (r * (x * y - m)) ≤ 1 + r * (x * y - m)
      + (r * (8 * τ)) ^ 2 * Real.exp 1
        * (Real.exp (x ^ 2 / (4 * τ)) + Real.exp (y ^ 2 / (4 * τ))) := by
  set W := x * y - m with hW
  set z := |W| / (8 * τ) with hz
  have hz0 : 0 ≤ z := by positivity
  have hWz : |W| = 8 * τ * z := by rw [hz]; field_simp
  have h1 := exp_le_quadratic (r * W)
  have h2 : (r * W) ^ 2 = (r * (8 * τ)) ^ 2 * z ^ 2 := by
    rw [mul_pow, ← sq_abs W, hWz]; ring
  have h3 : |r * W| ≤ z := by
    rw [abs_mul, hWz, ← mul_assoc]
    exact mul_le_of_le_one_left hz0 hr
  have h4 : z ^ 2 ≤ 2 * Real.exp z := by
    have := Real.quadratic_le_exp_of_nonneg hz0
    linarith
  set p := x ^ 2 / (4 * τ)
  set q := y ^ 2 / (4 * τ)
  have h5 : 2 * z ≤ 1 + (p + q) / 2 := by
    have a1 : |W| ≤ (x ^ 2 + y ^ 2) / 2 + τ := by
      have b1 : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
      have b2 : |W| ≤ |x * y| + |m| := by rw [hW]; exact abs_sub _ _
      linarith
    have a2 : 2 * z ≤ 2 * (((x ^ 2 + y ^ 2) / 2 + τ) / (8 * τ)) := by
      rw [hz]
      gcongr
    have a3 : 2 * (((x ^ 2 + y ^ 2) / 2 + τ) / (8 * τ)) = 1 / 4 + (p + q) / 2 := by
      simp only [p, q]
      field_simp
      ring
    linarith
  have h6 : 2 * Real.exp (2 * z) ≤ Real.exp 1 * (Real.exp p + Real.exp q) := by
    have a1 : Real.exp (2 * z) ≤ Real.exp 1 * (Real.exp (p / 2) * Real.exp (q / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have a2 : Real.exp p = Real.exp (p / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have a3 : Real.exp q = Real.exp (q / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [a2, a3]
    nlinarith [sq_nonneg (Real.exp (p / 2) - Real.exp (q / 2)), Real.exp_pos 1]
  have h7 : z ^ 2 * Real.exp |r * W| ≤ Real.exp 1 * (Real.exp p + Real.exp q) := by
    calc z ^ 2 * Real.exp |r * W| ≤ 2 * Real.exp z * Real.exp z :=
          mul_le_mul h4 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (2 * z) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := h6
  rw [h2, mul_assoc] at h1
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (r * (8 * τ)))
  rw [← mul_assoc] at h8
  linarith

/-- `E exp(r (X Y - E X Y)) ≤ exp(C r² τ²)` for `|r| ≤ 1 / (8 τ)`. -/
theorem mgf_centred_prod_le [IsProbabilityMeasure μ] (hX : HasSubgaussianMGF X c μ)
    (hY : HasSubgaussianMGF Y c' μ) (hτ : 0 < τ) (hc : c ≤ τ) (hc' : c' ≤ τ)
    (hm : |∫ ω, X ω * Y ω ∂μ| ≤ τ) {r : ℝ} (hr : |r| * (8 * τ) ≤ 1) :
    Integrable (fun ω => Real.exp (r * (X ω * Y ω - ∫ ω, X ω * Y ω ∂μ))) μ ∧
    ∫ ω, Real.exp (r * (X ω * Y ω - ∫ ω, X ω * Y ω ∂μ)) ∂μ
      ≤ Real.exp ((r * (8 * τ)) ^ 2 * (2 * Real.exp 1 * sqConst)) := by
  set m := ∫ ω, X ω * Y ω ∂μ with hmdef
  have i0 : Integrable (fun ω => X ω * Y ω) μ := by
    have h1 : MemLp X 2 μ := by simpa using hX.memLp 2
    have h2 : MemLp Y 2 μ := by simpa using hY.memLp 2
    exact h1.integrable_mul h2
  have i4 : Integrable (fun ω => r * (X ω * Y ω - m)) μ :=
    (i0.sub (integrable_const _)).const_mul _
  have i1 : Integrable (fun ω => 1 + r * (X ω * Y ω - m)) μ := (integrable_const _).add i4
  have i2 : Integrable (fun ω => (r * (8 * τ)) ^ 2 * Real.exp 1
      * (Real.exp (X ω ^ 2 / (4 * τ)) + Real.exp (Y ω ^ 2 / (4 * τ)))) μ :=
    ((integrable_exp_sq hX hτ hc).add (integrable_exp_sq hY hτ hc')).const_mul _
  have hle : ∀ ω, Real.exp (r * (X ω * Y ω - m)) ≤ 1 + r * (X ω * Y ω - m)
      + (r * (8 * τ)) ^ 2 * Real.exp 1
        * (Real.exp (X ω ^ 2 / (4 * τ)) + Real.exp (Y ω ^ 2 / (4 * τ))) := fun ω =>
    exp_centred_prod_le hτ hm hr
  have i3 : Integrable (fun ω => Real.exp (r * (X ω * Y ω - m))) μ := by
    refine (i1.add i2).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Real.measurable_exp.comp_aemeasurable
        ((i0.aemeasurable.sub_const _).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle ω
  refine ⟨i3, (integral_mono i3 (i1.add i2) hle).trans ?_⟩
  have e1 : ∫ ω, (1 + r * (X ω * Y ω - m)) ∂μ = 1 := by
    rw [integral_add (integrable_const _) i4,
      integral_const_mul, integral_sub i0 (integrable_const _)]
    simp [← hmdef]
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e2 ⊢
  rw [e2, e1, integral_const_mul, integral_add (integrable_exp_sq hX hτ hc)
    (integrable_exp_sq hY hτ hc')]
  have h1 := integral_exp_sq_le hX hτ hc
  have h2 := integral_exp_sq_le hY hτ hc'
  have h3 : (r * (8 * τ)) ^ 2 * Real.exp 1 * (∫ ω, Real.exp (X ω ^ 2 / (4 * τ)) ∂μ
      + ∫ ω, Real.exp (Y ω ^ 2 / (4 * τ)) ∂μ)
      ≤ (r * (8 * τ)) ^ 2 * (2 * Real.exp 1 * sqConst) := by
    calc _ ≤ (r * (8 * τ)) ^ 2 * Real.exp 1 * (sqConst + sqConst) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  have h4 := Real.add_one_le_exp ((r * (8 * τ)) ^ 2 * (2 * Real.exp 1 * sqConst))
  linarith

end JepaIsotropy

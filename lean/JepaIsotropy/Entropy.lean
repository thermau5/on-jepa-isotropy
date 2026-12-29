import JepaIsotropy.Gauge
import JepaIsotropy.GaussianTools

/-!
# Gaussian maximum entropy

Lemmas A.11 and A.12.  The entropy `-∫ p log p` is defined with values in `[-∞, ∞]`, as the
integral of the positive part minus the integral of the negative part.  For a nondegenerate
covariance the positive part is integrable, so this value is always well-defined and the two
lemmas need no integrability assumption.  When `p log p` is integrable, the value is the usual
real integral.
-/

namespace JepaIsotropy

set_option linter.unusedSectionVars false

open Matrix Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MatrixOrder

/-! ### Gibbs' inequality for densities -/

section Gibbs

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

lemma gibbs_eq {p g : ℝ} (hg : 0 < g) :
    p * Real.log p - p * Real.log g - p + g = g * InformationTheory.klFun (p / g) := by
  rw [InformationTheory.klFun_apply]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Real.log_div hp hg.ne']
    field_simp
    ring

lemma gibbs_nonneg {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) :
    0 ≤ p * Real.log p - p * Real.log g - p + g := by
  rw [gibbs_eq hg]
  exact mul_nonneg hg.le (InformationTheory.klFun_nonneg (by positivity))

lemma gibbs_eq_zero {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) :
    p * Real.log p - p * Real.log g - p + g = 0 ↔ p = g := by
  rw [gibbs_eq hg, mul_eq_zero, or_iff_right hg.ne',
    InformationTheory.klFun_eq_zero_iff (by positivity), div_eq_one_iff_eq hg.ne']

/-- The entropy `-∫ p log p` of a density, with values in `[-∞, ∞]`. -/
noncomputable def densEntropy (ν : Measure α) (p : α → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (-(p x * Real.log (p x))) ∂ν : ℝ≥0∞) : EReal)
    - ((∫⁻ x, ENNReal.ofReal (p x * Real.log (p x)) ∂ν : ℝ≥0∞) : EReal)

/-- If `p log p` is integrable, the entropy is the usual integral. -/
lemma densEntropy_of_integrable {p : α → ℝ}
    (h : Integrable (fun x => p x * Real.log (p x)) ν) :
    densEntropy ν p = ((-∫ x, p x * Real.log (p x) ∂ν : ℝ) : EReal) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (p x * Real.log (p x)) ∂ν ≠ ∞ := h.lintegral_lt_top.ne
  have h2 : ∫⁻ x, ENNReal.ofReal (-(p x * Real.log (p x))) ∂ν ≠ ∞ := h.neg.lintegral_lt_top.ne
  rw [densEntropy, integral_eq_lintegral_pos_part_sub_lintegral_neg_part h, neg_sub,
    EReal.coe_sub, EReal.coe_ennreal_toReal h2, EReal.coe_ennreal_toReal h1]

variable {p g : α → ℝ} {B : ℝ}

/-- The positive part of `-p log p` is integrable, for every density `p` whose cross entropy with
`g` is finite. -/
lemma lintegral_neg_mul_log_ne_top (hp : Integrable p ν) (hp0 : ∀ x, 0 ≤ p x)
    (hg : Integrable g ν) (hg0 : ∀ x, 0 < g x)
    (hpg : Integrable (fun x => p x * Real.log (g x)) ν) :
    ∫⁻ x, ENNReal.ofReal (-(p x * Real.log (p x))) ∂ν ≠ ∞ := by
  have h1 := ((hpg.neg.sub hp).add hg).lintegral_lt_top
  refine (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h1).ne
  have := gibbs_nonneg (hp0 x) (hg0 x)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  linarith

/-- The entropy is `-∞` when `p log p` is not integrable. -/
lemma densEntropy_of_not_integrable (hp : Integrable p ν) (hp0 : ∀ x, 0 ≤ p x)
    (hg : Integrable g ν) (hg0 : ∀ x, 0 < g x)
    (hpg : Integrable (fun x => p x * Real.log (g x)) ν)
    (h : ¬ Integrable (fun x => p x * Real.log (p x)) ν) : densEntropy ν p = ⊥ := by
  have h1 := lintegral_neg_mul_log_ne_top hp hp0 hg hg0 hpg
  have hm : AEStronglyMeasurable (fun x => p x * Real.log (p x)) ν :=
    (hp.1.aemeasurable.mul hp.1.aemeasurable.log).aestronglyMeasurable
  have h2 : ∫⁻ x, ENNReal.ofReal (p x * Real.log (p x)) ∂ν = ∞ := by
    by_contra h2
    refine h ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have e : ∀ x, ENNReal.ofReal ‖p x * Real.log (p x)‖
        ≤ ENNReal.ofReal (p x * Real.log (p x)) + ENNReal.ofReal (-(p x * Real.log (p x))) := by
      intro x
      rw [Real.norm_eq_abs]
      rcases abs_cases (p x * Real.log (p x)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact le_self_add
      · exact le_add_self
    refine (lintegral_mono e).trans_lt ?_
    rw [lintegral_add_left' hm.aemeasurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h2, lt_top_iff_ne_top.2 h1⟩
  rw [densEntropy, h2, ← EReal.coe_ennreal_toReal h1]
  rfl

/-- Among the densities `p` with `-∫ p log g = B`, the density `g` alone has the largest
entropy. -/
theorem densEntropy_le (hp : Integrable p ν) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∫ x, p x ∂ν = 1)
    (hg : Integrable g ν) (hg0 : ∀ x, 0 < g x) (hg1 : ∫ x, g x ∂ν = 1)
    (hpg : Integrable (fun x => p x * Real.log (g x)) ν)
    (hB : ∫ x, p x * Real.log (g x) ∂ν = -B) :
    densEntropy ν p ≤ B ∧ (densEntropy ν p = B ↔ p =ᵐ[ν] g) := by
  by_cases h : Integrable (fun x => p x * Real.log (p x)) ν
  · have hD : Integrable (fun x => p x * Real.log (p x) - p x * Real.log (g x) - p x + g x) ν :=
      ((h.sub hpg).sub hp).add hg
    have e : ∫ x, (p x * Real.log (p x) - p x * Real.log (g x) - p x + g x) ∂ν
        = (∫ x, p x * Real.log (p x) ∂ν) + B := by
      have e1 := integral_add ((h.sub hpg).sub hp) hg
      have e2 := integral_sub (h.sub hpg) hp
      have e3 := integral_sub h hpg
      simp only [Pi.sub_apply] at e1 e2
      rw [e1, e2, e3, hp1, hg1, hB]
      ring
    have hnn : 0 ≤ fun x => p x * Real.log (p x) - p x * Real.log (g x) - p x + g x :=
      fun x => gibbs_nonneg (hp0 x) (hg0 x)
    rw [densEntropy_of_integrable h, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨by linarith [integral_nonneg (μ := ν) hnn], ?_⟩
    have h0 := integral_eq_zero_iff_of_nonneg hnn hD
    rw [e] at h0
    rw [show (-∫ x, p x * Real.log (p x) ∂ν = B) ↔ (∫ x, p x * Real.log (p x) ∂ν) + B = 0 from
      ⟨fun h => by linarith, fun h => by linarith⟩, h0]
    exact ⟨fun h => h.mono fun x hx => (gibbs_eq_zero (hp0 x) (hg0 x)).1 hx,
      fun h => h.mono fun x hx => (gibbs_eq_zero (hp0 x) (hg0 x)).2 hx⟩
  · rw [densEntropy_of_not_integrable hp hp0 hg hg0 hpg h]
    refine ⟨bot_le, fun hb => absurd hb (EReal.bot_ne_coe _), fun hb => absurd ?_ h⟩
    refine hpg.congr (hb.mono fun x hx => ?_)
    simp only [hx]

end Gibbs

/-! ### The normal distribution on `ℝ^d` -/

variable {d : ℕ}

/-- The distribution `N(m, S)` on `ℝ^d`. -/
noncomputable def normalLaw (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Fin d → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp

instance (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (normalLaw m S) := by
  unfold normalLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The density of `N(m, S)`. -/
noncomputable def normalDens (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) : ℝ :=
  (√((2 * Real.pi) ^ d * S.det))⁻¹ * Real.exp (-(1 / 2) * ((y - m) ⬝ᵥ S⁻¹ *ᵥ (y - m)))

lemma normalDens_pos {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (y : Fin d → ℝ) : 0 < normalDens m S y := by
  have := hS.det_pos
  unfold normalDens
  positivity

lemma measurable_normalDens (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (normalDens m S) := by
  have : Continuous (normalDens m S) := by
    unfold normalDens
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  exact this.measurable

lemma normal_zero_one_eq :
    normalLaw (0 : Fin d → ℝ) 1
      = volume.withDensity fun y => ENNReal.ofReal (normalDens 0 1 y) := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have e : normalLaw (0 : Fin d → ℝ) 1
      = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
    rw [normalLaw, WithLp.toLp_zero, multivariateGaussian_zero_one]
  ext s hs
  rw [e, Measure.map_apply (by fun_prop) hs, stdGaussian_eq_withDensity,
    withDensity_apply _ (hs.preimage (by fun_prop)), withDensity_apply _ hs,
    ← hv.setLIntegral_comp_preimage hs (measurable_normalDens 0 1).ennreal_ofReal]
  refine setLIntegral_congr_fun (hs.preimage (by fun_prop)) fun x _ => ?_
  have hx : (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp x) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : √((2 * Real.pi) ^ d) = (2 * Real.pi) ^ (d / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  change _ = ENNReal.ofReal (normalDens 0 1 (WithLp.ofLp x))
  rw [normalDens, gaussDens, gaussConst, finrank_euclideanSpace_fin, Matrix.det_one, mul_one,
    sub_zero, inv_one, Matrix.one_mulVec, hx, hc]

lemma normal_eq_map (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    normalLaw m S = (normalLaw 0 1).map fun x => m + CFC.sqrt S *ᵥ x := by
  have h2 : Measurable fun x : Fin d → ℝ => m + CFC.sqrt S *ᵥ x := by
    simp only [measurable_pi_iff, Matrix.mulVec, dotProduct, Pi.add_apply]
    fun_prop
  rw [normalLaw, normalLaw, WithLp.toLp_zero, multivariateGaussian_zero_one, multivariateGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map h2 (by fun_prop)]
  rfl

lemma sqrt_mul_self_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  refine ⟨CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, ?_⟩
  have h : (CFC.sqrt S).IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- `N(m, S)` has the density `normalDens m S`. -/
theorem normal_eq_withDensity (m : Fin d → ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    normalLaw m S = volume.withDensity fun y => ENNReal.ofReal (normalDens m S y) := by
  obtain ⟨hB, hBt⟩ := sqrt_mul_self_of_posDef hS
  set B := CFC.sqrt S with hBdef
  have hdet : B.det * B.det = S.det := by rw [← Matrix.det_mul, hB]
  have hB0 : B.det ≠ 0 := fun h => hS.det_pos.ne' (by rw [← hdet, h, zero_mul])
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB0
  have hf : Measurable fun x : Fin d → ℝ => m + B *ᵥ x := by
    simp only [measurable_pi_iff, Matrix.mulVec, dotProduct, Pi.add_apply]
    fun_prop
  have hvol : (volume : Measure (Fin d → ℝ))
      = ENNReal.ofReal |B.det| • volume.map fun x : Fin d → ℝ => m + B *ᵥ x := by
    have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hB0
    have h2 : (volume.map fun x : Fin d → ℝ => m + B *ᵥ x)
        = (volume.map B.mulVecLin).map fun x => m + x := by
      rw [Measure.map_map (measurable_const_add m)
        (LinearMap.continuous_of_finiteDimensional _).measurable]
      rfl
    rw [h2, h1, Measure.map_smul, map_add_left_eq_self, smul_smul, ← ENNReal.ofReal_mul
      (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hB0]
    · simp
    · exact (measurable_const_add m).aemeasurable
  have hdens : ∀ x, |B.det| * normalDens m S (m + B *ᵥ x) = normalDens 0 1 x := by
    intro x
    have hq : (m + B *ᵥ x - m) ⬝ᵥ S⁻¹ *ᵥ (m + B *ᵥ x - m) = x ⬝ᵥ x := by
      rw [add_sub_cancel_left, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hBt, ← hB, Matrix.mul_inv_rev,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
    have hs : √((2 * Real.pi) ^ d * S.det) = √((2 * Real.pi) ^ d) * |B.det| := by
      rw [Real.sqrt_mul (by positivity), ← hdet, Real.sqrt_mul_self_eq_abs]
    have h3 : |B.det| ≠ 0 := abs_ne_zero.2 hB0
    rw [normalDens, normalDens, hq, hs, sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one,
      mul_one, mul_inv]
    field_simp
  rw [normal_eq_map, normal_zero_one_eq]
  have hgm := (measurable_normalDens m S).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf), withDensity_apply _ hs]
  conv_rhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hs hgm hf, smul_eq_mul,
    ← lintegral_const_mul _ (show Measurable fun x =>
      ENNReal.ofReal (normalDens m S (m + B *ᵥ x)) from hgm.comp hf)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdens]

lemma integrable_normalDens (m : Fin d → ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (normalDens m S) volume ∧ ∫ y, normalDens m S y = 1 := by
  have h1 : ∫⁻ y, ENNReal.ofReal (normalDens m S y) = 1 := by
    have h := measure_univ (μ := normalLaw m S)
    rwa [normal_eq_withDensity m hS, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
  have hnn : 0 ≤ᵐ[volume] normalDens m S := Eventually.of_forall fun y => (normalDens_pos hS y).le
  have hm := (measurable_normalDens m S).aestronglyMeasurable (μ := volume)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, h1]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, h1, ENNReal.toReal_one]

lemma log_normalDens (m : Fin d → ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (y : Fin d → ℝ) : Real.log (normalDens m S y)
      = -(1 / 2 * Real.log ((2 * Real.pi) ^ d * S.det))
        - 1 / 2 * ((y - m) ⬝ᵥ S⁻¹ *ᵥ (y - m)) := by
  have := hS.det_pos
  rw [normalDens, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity)]
  ring

/-- A vector with distribution `N(m, S)` has covariance `S`. -/
theorem cov_eq_of_normal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin d → ℝ}
    (hX : AEMeasurable X μ) {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (h : μ.map X = normalLaw m S) : cov μ X = S := by
  have hc : ∀ i, Measurable fun x : Fin d → ℝ => x i := fun i => measurable_pi_apply i
  ext i j
  have h1 := covariance_map_fun (μ := μ) (hc i).aestronglyMeasurable
    (hc j).aestronglyMeasurable hX
  rw [h, normalLaw, covariance_map_fun (hc i).aestronglyMeasurable (hc j).aestronglyMeasurable
    (by fun_prop), covariance_eval_multivariateGaussian hS] at h1
  exact h1.symm

/-! ### Entropy of a random vector -/

section Entropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Lebesgue density of `X`, as a real function. -/
noncomputable def dens (μ : Measure Ω) (X : Ω → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (pdf X μ volume x).toReal

/-- The differential entropy `h(X) = -∫ p log p`, with values in `[-∞, ∞]`. -/
noncomputable def entropy (μ : Measure Ω) (X : Ω → Fin d → ℝ) : EReal :=
  densEntropy volume (dens μ X)

/-- The differential entropy `h(X) = -∫ p log p` as a real integral.  It is meaningful when
`p log p` is integrable. -/
noncomputable def entropyReal (μ : Measure Ω) (X : Ω → Fin d → ℝ) : ℝ :=
  -∫ x, dens μ X x * Real.log (dens μ X x)

/-- The two definitions agree when `p log p` is integrable. -/
theorem entropy_eq_entropyReal {X : Ω → Fin d → ℝ}
    (h : Integrable (fun x => dens μ X x * Real.log (dens μ X x)) volume) :
    entropy μ X = entropyReal μ X := densEntropy_of_integrable h

/-- The entropy may be computed from any density of `X`. -/
theorem entropy_eq_of_density [IsProbabilityMeasure μ] {X : Ω → Fin d → ℝ}
    {q : (Fin d → ℝ) → ℝ} (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (h : μ.map X = volume.withDensity fun x => ENNReal.ofReal (q x)) :
    entropy μ X = densEntropy volume q := by
  have h1 : dens μ X =ᵐ[volume] q := by
    have h2 := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ)) hq.ennreal_ofReal
    rw [← h] at h2
    filter_upwards [h2] with x hx
    rw [dens, pdf_def, hx, ENNReal.toReal_ofReal (hq0 x)]
  unfold entropy densEntropy
  congr 2 <;> refine lintegral_congr_ae (h1.mono fun x hx => ?_) <;> simp only [hx]

variable [IsProbabilityMeasure μ] {X : Ω → Fin d → ℝ} [HasPDF X μ volume]

lemma dens_nonneg (x : Fin d → ℝ) : 0 ≤ dens μ X x := ENNReal.toReal_nonneg

lemma map_eq_withDensity_dens :
    μ.map X = volume.withDensity fun x => ENNReal.ofReal (dens μ X x) := by
  rw [map_eq_withDensity_pdf X μ volume]
  refine withDensity_congr_ae ?_
  have h : ∀ᵐ x ∂volume, pdf X μ volume x < ∞ := pdf.ae_lt_top
  filter_upwards [h] with x hx
  rw [dens, ENNReal.ofReal_toReal hx.ne]

lemma dens_ae_eq_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (m : Fin d → ℝ) :
    dens μ X =ᵐ[volume] normalDens m S ↔ μ.map X = normalLaw m S := by
  have hm : Measurable (dens μ X) := (measurable_pdf X μ volume).ennreal_toReal
  rw [map_eq_withDensity_dens (μ := μ) (X := X), normal_eq_withDensity m hS,
    withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal.aemeasurable
      (measurable_normalDens m S).ennreal_ofReal.aemeasurable]
  refine ⟨fun h => h.mono fun x hx => by simp only [hx], fun h => h.mono fun x hx => ?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (dens_nonneg x) (normalDens_pos hS x).le).1 hx

/-- A nondegenerate covariance makes the coordinates square integrable. -/
lemma memLp_of_cov {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hcov : cov μ X = S)
    (i : Fin d) : MemLp (fun ω => X ω i - ∫ ω', X ω' i ∂μ) 2 μ := by
  have hX : AEMeasurable (fun ω => X ω i) μ :=
    (measurable_pi_apply i).comp_aemeasurable (HasPDF.aemeasurable X μ volume)
  rw [memLp_two_iff_integrable_sq (hX.sub_const _).aestronglyMeasurable]
  by_contra h
  have h1 : S i i = ∫ ω, (X ω i - ∫ ω', X ω' i ∂μ) ^ 2 ∂μ := by
    rw [← hcov, cov, Matrix.of_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [sq])
  rw [integral_undef h] at h1
  exact hS.diag_pos.ne' h1

/-- `E (X - m)ᵀ S⁻¹ (X - m) = d`. -/
lemma integral_mahalanobis {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = m i) (hcov : cov μ X = S) :
    Integrable (fun ω => (X ω - m) ⬝ᵥ S⁻¹ *ᵥ (X ω - m)) μ ∧
      ∫ ω, (X ω - m) ⬝ᵥ S⁻¹ *ᵥ (X ω - m) ∂μ = d := by
  have hL : ∀ i, MemLp (fun ω => X ω i - m i) 2 μ := fun i => by
    simpa only [hm] using memLp_of_cov hS hcov i
  have hI : ∀ i j, Integrable (fun ω => S⁻¹ i j * ((X ω i - m i) * (X ω j - m j))) μ :=
    fun i j => ((hL i).integrable_mul (hL j)).const_mul _
  have e : ∀ ω, (X ω - m) ⬝ᵥ S⁻¹ *ᵥ (X ω - m)
      = ∑ i, ∑ j, S⁻¹ i j * ((X ω i - m i) * (X ω j - m j)) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc : ∀ i j, ∫ ω, (X ω i - m i) * (X ω j - m j) ∂μ = S i j := fun i j => by
    rw [← hcov, cov, Matrix.of_apply]
    simp only [hm]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  have h1 : (S⁻¹ * Sᵀ).trace = d := by
    have ht : Sᵀ = S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.1
    rw [ht, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS.det_pos.ne'), Matrix.trace_one,
      Fintype.card_fin]
  rw [← h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hc]

/-- The cross entropy of `X` with the normal distribution of the same mean and covariance. -/
lemma integral_dens_mul_log {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = m i) (hcov : cov μ X = S) :
    Integrable (fun x => dens μ X x * Real.log (normalDens m S x)) volume ∧
      ∫ x, dens μ X x * Real.log (normalDens m S x)
        = -(1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * S.det)) := by
  obtain ⟨h1, h2⟩ := integral_mahalanobis hS hm hcov
  have hl : Measurable fun x => Real.log (normalDens m S x) := (measurable_normalDens m S).log
  have hXm := HasPDF.aemeasurable X μ volume
  have hi : Integrable (fun ω => Real.log (normalDens m S (X ω))) μ := by
    simp only [log_normalDens m hS]
    exact (integrable_const _).sub (h1.const_mul _)
  refine ⟨(pdf.integrable_pdf_smul_iff (X := X)
    hl.aestronglyMeasurable).2 hi, ?_⟩
  have h3 : ∫ x, (pdf X μ volume x).toReal • Real.log (normalDens m S x)
      = ∫ ω, Real.log (normalDens m S (X ω)) ∂μ := pdf.integral_pdf_smul hl.aestronglyMeasurable
  simp only [smul_eq_mul] at h3
  have hd := hS.det_pos
  change ∫ x, (pdf X μ volume x).toReal * Real.log (normalDens m S x) = _
  rw [h3]
  simp only [log_normalDens m hS]
  rw [integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul, h2,
    integral_const, probReal_univ, one_smul,
    show (2 * Real.pi * Real.exp 1) ^ d * S.det = (2 * Real.pi) ^ d * S.det * Real.exp 1 ^ d by
      rw [mul_pow _ (Real.exp 1)]; ring,
    Real.log_mul (x := (2 * Real.pi) ^ d * S.det) (by positivity) (by positivity), Real.log_pow,
    Real.log_exp]
  ring

/-- **Lemma A.11 (Gaussian maximum entropy under fixed covariance).**  No integrability is
assumed: the entropy takes the value `-∞` when `p log p` is not integrable. -/
theorem gaussian_max_entropy {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = m i) (hcov : cov μ X = S) :
    entropy μ X ≤ ((1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * S.det) : ℝ) : EReal) ∧
      (entropy μ X = ((1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * S.det) : ℝ) : EReal) ↔
        μ.map X = normalLaw m S) := by
  obtain ⟨h1, h2⟩ := integral_dens_mul_log hS hm hcov
  obtain ⟨h3, h4⟩ := integrable_normalDens m hS
  have h5 : Integrable (dens μ X) volume := Measure.integrable_toReal_rnDeriv
  have h6 : ∫ x, dens μ X x = 1 := by
    have h := Measure.integral_toReal_rnDeriv
      (show μ.map X ≪ volume from HasPDF.absolutelyContinuous)
    have hp := (Measure.isProbabilityMeasure_map_iff (HasPDF.aemeasurable X μ volume)).2 ‹_›
    rwa [probReal_univ] at h
  rw [← dens_ae_eq_iff hS m]
  exact densEntropy_le h5 dens_nonneg h6 h3 (normalDens_pos hS) h4 h1 h2

/-- The entropy is never `+∞`, and it is `-∞` exactly when `p log p` is not integrable. -/
theorem entropy_eq_bot_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hcov : cov μ X = S) :
    entropy μ X = ⊥ ↔ ¬ Integrable (fun x => dens μ X x * Real.log (dens μ X x)) volume := by
  obtain ⟨h1, -⟩ := integral_dens_mul_log hS (fun _ => rfl) hcov
  refine ⟨fun h hi => ?_, fun h =>
    densEntropy_of_not_integrable Measure.integrable_toReal_rnDeriv dens_nonneg
    (integrable_normalDens _ hS).1 (normalDens_pos hS) h1 h⟩
  rw [entropy_eq_entropyReal hi] at h
  exact EReal.coe_ne_bot _ h

/-- **Lemma A.11** for the real integral, when `p log p` is integrable. -/
theorem gaussian_max_entropyReal {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = m i) (hcov : cov μ X = S)
    (hi : Integrable (fun x => dens μ X x * Real.log (dens μ X x)) volume) :
    entropyReal μ X ≤ 1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * S.det) ∧
      (entropyReal μ X = 1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * S.det) ↔
        μ.map X = normalLaw m S) := by
  have h := gaussian_max_entropy hS hm hcov
  rwa [entropy_eq_entropyReal hi, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff] at h

end Entropy

/-! ### The trace constraint -/

/-- For `x > 0`, `log x ≤ x - 1` with equality only at `1`. -/
lemma log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) : Real.log x = x - 1 ↔ x = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  exact (Real.log_lt_sub_one_of_pos hx hne).ne h

/-- `log det C ≤ d log (tr C / d)`, with equality only for multiples of the identity. -/
theorem log_det_le {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) {τ : ℝ} (hτ : C.trace = τ) :
    Real.log C.det ≤ d * Real.log (τ / d) ∧
      (Real.log C.det = d * Real.log (τ / d) ↔ C = (τ / d) • 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim C ((τ / (0 : ℕ)) • 1)]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsum : ∑ i, hC.1.eigenvalues i = τ := by
    rw [← hτ, hC.1.trace_eq_sum_eigenvalues]; simp
  have hτ0 : 0 < τ := by
    rw [← hsum]; exact Finset.sum_pos (fun i _ => hC.eigenvalues_pos i) univ_nonempty
  set s := τ / d with hs
  have hs0 : 0 < s := div_pos hτ0 hd'
  have hdet : Real.log C.det = ∑ i, Real.log (hC.1.eigenvalues i) := by
    rw [hC.1.det_eq_prod_eigenvalues, ← Real.log_prod fun i _ => (hC.eigenvalues_pos i).ne']
    simp
  have hterm : ∀ i, 0 ≤ (hC.1.eigenvalues i / s - 1) - Real.log (hC.1.eigenvalues i / s) :=
    fun i => by
      have := Real.log_le_sub_one_of_pos (div_pos (hC.eigenvalues_pos i) hs0)
      linarith
  have hgap : ∑ i, ((hC.1.eigenvalues i / s - 1) - Real.log (hC.1.eigenvalues i / s))
      = d * Real.log s - Real.log C.det := by
    have h1 : ∀ i, Real.log (hC.1.eigenvalues i / s) = Real.log (hC.1.eigenvalues i) - Real.log s :=
      fun i => Real.log_div (hC.eigenvalues_pos i).ne' hs0.ne'
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_div, hsum, hdet]
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hs]
    field_simp
    ring
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ univ) => hterm i
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · have h0 : ∑ i, ((hC.1.eigenvalues i / s - 1) - Real.log (hC.1.eigenvalues i / s)) = 0 := by
      rw [hgap, h, sub_self]
    have hall : hC.1.eigenvalues = fun _ => s := funext fun i => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h0 i (mem_univ i)
      have h2 := (log_eq_sub_one_iff (div_pos (hC.eigenvalues_pos i) hs0)).1 (by linarith)
      rwa [div_eq_one_iff_eq hs0.ne'] at h2
    have h3 := hC.1.spectral_theorem
    rw [hall] at h3
    rw [h3]
    have e : (diagonal (RCLike.ofReal ∘ fun _ : Fin d => s) : Matrix (Fin d) (Fin d) ℝ)
        = s • 1 := by
      rw [Matrix.smul_one_eq_diagonal]; rfl
    rw [e, map_smul, map_one]
  · rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow]

section Trace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin d → ℝ} [HasPDF X μ volume]

lemma log_bound_eq {x : ℝ} (hx : 0 < x) :
    1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * x)
      = d / 2 * Real.log (2 * Real.pi * Real.exp 1) + 1 / 2 * Real.log x := by
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]
  ring

/-- The second inequality of Lemma A.12, with its equality case. -/
theorem trace_bound {C : Matrix (Fin d) (Fin d) ℝ} {τ : ℝ} (hC : C.PosDef) (hτ : C.trace = τ) :
    1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det)
        ≤ d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) ∧
      (1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det)
        = d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) ↔ C = (τ / d) • 1) := by
  obtain ⟨h1, h2⟩ := log_det_le hC hτ
  have e : (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d))
      = d / 2 * Real.log (2 * Real.pi * Real.exp 1) + 1 / 2 * (d * Real.log (τ / d)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hτ0 : 0 < τ := by rw [← hτ]; exact hC.trace_pos
    have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    rw [Real.log_mul (by positivity) (by positivity)]
    ring
  rw [log_bound_eq hC.det_pos, e, ← h2]
  exact ⟨by linarith, fun h => by linarith, fun h => by linarith⟩

/-- **Lemma A.12 (trace-constrained maximum entropy).** -/
theorem trace_constrained_max_entropy {C : Matrix (Fin d) (Fin d) ℝ} {τ : ℝ} (hC : C.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = 0) (hcov : cov μ X = C) (hτ : C.trace = τ) :
    entropy μ X ≤ ((1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det) : ℝ) : EReal) ∧
      1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det)
        ≤ d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) ∧
      (entropy μ X = ((d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) : ℝ) : EReal) ↔
        μ.map X = normalLaw 0 ((τ / d) • 1)) := by
  obtain ⟨h1, h2⟩ := gaussian_max_entropy (m := 0) hC hm hcov
  obtain ⟨h3, h4⟩ := trace_bound hC hτ
  refine ⟨h1, h3, fun h => ?_, fun h => ?_⟩
  · have h5 : 1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det)
        = d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) :=
      le_antisymm h3 (EReal.coe_le_coe_iff.1 (h ▸ h1))
    rw [← h4.1 h5]
    exact h2.1 (by rw [h, h5])
  · have h5 : C = (τ / d) • 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Subsingleton.elim _ _
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hτ0 : 0 < τ := by rw [← hτ]; exact hC.trace_pos
      rw [← hcov]
      exact cov_eq_of_normal (HasPDF.aemeasurable X μ volume)
        (Matrix.PosSemidef.one.smul (by positivity)) h
    rw [← h4.2 h5]
    exact h2.2 (by rw [h, ← h5])

/-- **Lemma A.12** for the real integral, when `p log p` is integrable. -/
theorem trace_constrained_max_entropyReal {C : Matrix (Fin d) (Fin d) ℝ} {τ : ℝ} (hC : C.PosDef)
    (hm : ∀ i, ∫ ω, X ω i ∂μ = 0) (hcov : cov μ X = C) (hτ : C.trace = τ)
    (hi : Integrable (fun x => dens μ X x * Real.log (dens μ X x)) volume) :
    entropyReal μ X ≤ 1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det) ∧
      1 / 2 * Real.log ((2 * Real.pi * Real.exp 1) ^ d * C.det)
        ≤ d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) ∧
      (entropyReal μ X = d / 2 * Real.log (2 * Real.pi * Real.exp 1 * (τ / d)) ↔
        μ.map X = normalLaw 0 ((τ / d) • 1)) := by
  have h := trace_constrained_max_entropy hC hm hcov hτ
  rwa [entropy_eq_entropyReal hi, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff] at h

end Trace

end JepaIsotropy

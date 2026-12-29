import JepaIsotropy.Noise
import JepaIsotropy.EffRankLower
import JepaIsotropy.EffRankMgf

/-!
# The two sides of the variational argument

`lower_bound` bounds `exp (l uᵀ D v)` for unit `u, v` by a Gaussian integral over a fixed set, and
`exp_moment_le` bounds the expectation of its integrand over the sample.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

variable {q n : ℕ}

/-! ### The quadratic form of `M` -/

/-- `M = Gᵀ G` with `‖G‖² = ‖M‖`. -/
lemma exists_gram {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) :
    ∃ G : Matrix (Fin q) (Fin q) ℝ, gram G = M ∧ ‖G‖ ^ 2 = ‖M‖ := by
  obtain ⟨G, hG, -, hGG⟩ := exists_root hM
  refine ⟨G, by rw [gram, hG, hGG], ?_⟩
  have h := Matrix.l2_opNorm_conjTranspose_mul_self G
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hG, hGG] at h
  rw [h, sq]

lemma nsq_add_le {k : ℕ} (x y : Fin k → ℝ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

lemma nsq_smul {k : ℕ} (c : ℝ) (x : Fin k → ℝ) : nsq (c • x) = c ^ 2 * nsq x := by
  simp only [nsq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

/-- `|xᵀ M y| ≤ (xᵀ M x + yᵀ M y) / 2`. -/
lemma abs_bilin_le {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) (x y : Fin q → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ (x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y)) / 2 := by
  obtain ⟨G, rfl, -⟩ := exists_gram hM
  rw [← nsq_mulVec, ← nsq_mulVec, gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, nsq, nsq, ← Finset.sum_add_distrib, Finset.sum_div, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((G *ᵥ x) i + (G *ᵥ y) i),
    sq_nonneg ((G *ᵥ x) i - (G *ᵥ y) i)]

/-- `{x : xᵀ M x ≤ c}`. -/
def ellip (M : Matrix (Fin q) (Fin q) ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {x | WithLp.ofLp x ⬝ᵥ (M *ᵥ WithLp.ofLp x) ≤ c}

lemma continuous_bilin (D : Matrix (Fin q) (Fin q) ℝ) :
    Continuous fun z : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) =>
      WithLp.ofLp z.1 ⬝ᵥ (D *ᵥ WithLp.ofLp z.2) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

lemma measurableSet_ellip (M : Matrix (Fin q) (Fin q) ℝ) (c : ℝ) :
    MeasurableSet (ellip M c) :=
  (isClosed_le ((continuous_bilin M).comp (continuous_id.prodMk continuous_id))
    continuous_const).measurableSet

lemma inner_eq_dot (x y : EuclideanSpace ℝ (Fin q)) :
    ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- `E xᵀ M x = Tr M` for a standard Gaussian `x`. -/
lemma integral_quad {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin q) => WithLp.ofLp x ⬝ᵥ (M *ᵥ WithLp.ofLp x))
        (stdGaussian (EuclideanSpace ℝ (Fin q))) ∧
      ∫ x : EuclideanSpace ℝ (Fin q), WithLp.ofLp x ⬝ᵥ (M *ᵥ WithLp.ofLp x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin q))) = M.trace := by
  obtain ⟨G, rfl, -⟩ := exists_gram hM
  have e : ∀ x : EuclideanSpace ℝ (Fin q), WithLp.ofLp x ⬝ᵥ (gram G *ᵥ WithLp.ofLp x)
      = ∑ i, ⟪(WithLp.toLp 2 (G i) : EuclideanSpace ℝ (Fin q)), x⟫ ^ 2 := by
    intro x
    rw [← nsq_mulVec, nsq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eq_dot]
    rfl
  have hi : ∀ i, Integrable (fun x => ⟪(WithLp.toLp 2 (G i) : EuclideanSpace ℝ (Fin q)), x⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) := fun i => (memLp_inner _).integrable_sq
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_inner_sq, ← nsq_eq_norm]
  rw [gram, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, nsq, Matrix.transpose_apply, sq]

lemma half_le_ellip {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) (h0 : 0 < M.trace) :
    ENNReal.ofReal (1 / 2)
      ≤ stdGaussian (EuclideanSpace ℝ (Fin q)) (ellip M (2 * M.trace)) := by
  obtain ⟨h1, h2⟩ := integral_quad hM
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => by
    simpa using hM.dotProduct_mulVec_nonneg (WithLp.ofLp x)) h1 (2 * M.trace)
  rw [h2] at h3
  set γ := stdGaussian (EuclideanSpace ℝ (Fin q))
  have h4 : γ.real (ellip M (2 * M.trace))ᶜ ≤ 1 / 2 := by
    refine (measureReal_mono (s₂ := {x | 2 * M.trace
      ≤ WithLp.ofLp x ⬝ᵥ (M *ᵥ WithLp.ofLp x)}) fun x hx => ?_).trans ?_
    · have hx' : ¬ WithLp.ofLp x ⬝ᵥ (M *ᵥ WithLp.ofLp x) ≤ 2 * M.trace := hx
      exact (not_le.1 hx').le
    · by_contra hc
      rw [not_le] at hc
      nlinarith
  rw [probReal_compl_eq_one_sub (measurableSet_ellip _ _)] at h4
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The lower bound -/

lemma lower_bound {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) {β : ℝ} (hβ : 0 < β)
    (hL : 0 < ‖M‖) (htr : M.trace = ‖M‖ * β) (D : Matrix (Fin q) (Fin q) ℝ)
    (u v : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (l : ℝ) :
    ENNReal.ofReal (Real.exp (l * β * (WithLp.ofLp u ⬝ᵥ (D *ᵥ WithLp.ofLp v)) - β) / 4)
      ≤ ∫⁻ y in ellip M (6 * (‖M‖ * β)), ∫⁻ x in ellip M (6 * (‖M‖ * β)),
          ENNReal.ofReal (Real.exp (l * (WithLp.ofLp x ⬝ᵥ (D *ᵥ WithLp.ofLp y))))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin q))) ∂(stdGaussian (EuclideanSpace ℝ (Fin q))) := by
  set S := ellip M (2 * M.trace) with hS
  have hsym : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simpa [hS, ellip, Matrix.mulVec_neg] using hx
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ.le
  have hsub : ∀ w : EuclideanSpace ℝ (Fin q), ‖w‖ = 1 → ∀ x ∈ S,
      √β • w + x ∈ ellip M (6 * (‖M‖ * β)) := by
    intro w hw x hx
    obtain ⟨G, hG, hG2⟩ := exists_gram hM
    simp only [hS, ellip, Set.mem_ofPred_eq, ← hG, ← nsq_mulVec] at hx ⊢
    rw [hG, htr] at hx
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    have h1 := nsq_add_le (√β • G *ᵥ WithLp.ofLp w) (G *ᵥ WithLp.ofLp x)
    have h2 := nsq_mulVec_le G (WithLp.ofLp w)
    rw [hG2, nsq_eq_norm (WithLp.ofLp w)] at h2
    simp only [WithLp.toLp_ofLp, hw, one_pow, mul_one] at h2
    rw [nsq_smul, hsq] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    rw [hG]
    linarith
  have hn : ∀ w : EuclideanSpace ℝ (Fin q), ‖w‖ = 1 → ‖√β • w‖ ^ 2 = β := by
    intro w hw
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs, hsq]
  have h := exp_mul_measure_le₂ (measurableSet_ellip M (6 * (‖M‖ * β)))
    (measurableSet_ellip M (2 * M.trace)) hsym (√β • u) (√β • v) (hsub u hu) (hsub v hv)
    (fun x y => l * (WithLp.ofLp x ⬝ᵥ (D *ᵥ WithLp.ofLp y)))
    (fun y => ⟨WithLp.toLp 2 (l • D *ᵥ WithLp.ofLp y), fun x => by
      rw [inner_eq_dot, dotProduct_comm]
      simp [smul_eq_mul]⟩)
    (fun x => ⟨WithLp.toLp 2 (l • (WithLp.ofLp x ᵥ* D)), fun y => by
      rw [inner_eq_dot, Matrix.dotProduct_mulVec]
      simp [smul_dotProduct, smul_eq_mul]⟩)
  refine le_trans ?_ h
  have hhalf := half_le_ellip hM (by rw [htr]; positivity)
  have e1 : l * (WithLp.ofLp (√β • u) ⬝ᵥ (D *ᵥ WithLp.ofLp (√β • v))) - ‖√β • u‖ ^ 2 / 2
      - ‖√β • v‖ ^ 2 / 2 = l * β * (WithLp.ofLp u ⬝ᵥ (D *ᵥ WithLp.ofLp v)) - β := by
    rw [hn u hu, hn v hv, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination l * (WithLp.ofLp u ⬝ᵥ (D *ᵥ WithLp.ofLp v)) * hsq
  rw [e1, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  rw [show (4 : ℝ)⁻¹ = 1 / 2 * (1 / 2) by norm_num, ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' hhalf hhalf

/-! ### The expectation over the sample -/

/-- `E ⟨x, X⟩ ⟨y, X⟩ = xᵀ E[X Xᵀ] y`. -/
lemma integral_dot_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (x y : Fin q → ℝ) :
    ∫ ω, (x ⬝ᵥ X ω) * (y ⬝ᵥ X ω) ∂μ = x ⬝ᵥ (moment μ X X *ᵥ y) := by
  have h := moment_mulVec hX hX (Matrix.of fun (_ : Fin 1) j => x j)
    (Matrix.of fun (_ : Fin 1) j => y j)
  have h1 := congrFun (congrFun h 0) 0
  have h2 : (Matrix.of (fun (_ : Fin 1) j => x j) * moment μ X X
      * (Matrix.of fun (_ : Fin 1) j => y j)ᵀ) 0 0 = x ⬝ᵥ (moment μ X X *ᵥ y) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
  rw [← h2, ← h1]
  rfl

section Sample

variable {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {μ₀ : Measure Ω₀}
  {μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
  {U0 : Ω₀ → Fin q → ℝ} {U : Fin n → Ω → Fin q → ℝ} {κ : NNReal}

/-- The sampling error of the second moment. -/
noncomputable def errM (μ₀ : Measure Ω₀) (U0 : Ω₀ → Fin q → ℝ) (U : Fin n → Ω → Fin q → ℝ)
    (ω : Ω) : Matrix (Fin q) (Fin q) ℝ :=
  moment (empirical n) (fun i => U i ω) (fun i => U i ω) - moment μ₀ U0 U0

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ₀] in
lemma n_mul_errM (hn : 0 < n) (x y : Fin q → ℝ) (ω : Ω) :
    n * (x ⬝ᵥ (errM μ₀ U0 U ω *ᵥ y))
      = ∑ i, ((x ⬝ᵥ U i ω) * (y ⬝ᵥ U i ω) - x ⬝ᵥ (moment μ₀ U0 U0 *ᵥ y)) := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h := integral_dot_mul (μ := empirical n) (X := fun i => U i ω)
    (fun _ => memLp_empirical hn _) x y
  rw [integral_empirical] at h
  rw [errM, Matrix.sub_mulVec, dotProduct_sub, ← h, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The exponential moment of the error at fixed `x, y`. -/
lemma exp_moment_le (hn : 0 < n) (hU : IsSubGaussian κ μ₀ U0) (hS : IsSample μ₀ μ U0 U) {τ : ℝ}
    (hτ : 0 < τ) {x y : Fin q → ℝ} (hx : (κ + 1) * (x ⬝ᵥ (moment μ₀ U0 U0 *ᵥ x)) ≤ τ)
    (hy : (κ + 1) * (y ⬝ᵥ (moment μ₀ U0 U0 *ᵥ y)) ≤ τ) {r : ℝ} (hr : |r| * (8 * τ) ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * n * (x ⬝ᵥ (errM μ₀ U0 U ω *ᵥ y)))) ∂μ
      ≤ ENNReal.ofReal (Real.exp (n * ((r * (8 * τ)) ^ 2 * (2 * Real.exp 1 * sqConst)))) := by
  have hM := moment_posSemidef hU.memLp
  have hκ : (0 : ℝ) ≤ κ := κ.2
  have q0 : ∀ z : Fin q → ℝ, 0 ≤ z ⬝ᵥ (moment μ₀ U0 U0 *ᵥ z) := fun z => by
    simpa using hM.dotProduct_mulVec_nonneg z
  have hprox : ∀ z : Fin q → ℝ, (κ + 1) * (z ⬝ᵥ (moment μ₀ U0 U0 *ᵥ z)) ≤ τ →
      ((κ * Real.toNNReal (z ⬝ᵥ (moment μ₀ U0 U0 *ᵥ z)) : NNReal) : ℝ) ≤ τ := by
    intro z hz
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (q0 z)]
    nlinarith [q0 z]
  set m := x ⬝ᵥ (moment μ₀ U0 U0 *ᵥ y) with hm
  have hint : ∫ ω, (x ⬝ᵥ U0 ω) * (y ⬝ᵥ U0 ω) ∂μ₀ = m := integral_dot_mul hU.memLp x y
  have hmτ : |m| ≤ τ := by
    have h1 := abs_bilin_le hM x y
    have h2 := mul_nonneg hκ (q0 x)
    have h3 := mul_nonneg hκ (q0 y)
    linarith
  obtain ⟨i1, i2⟩ := mgf_centred_prod_le (hU x) (hU y) hτ (hprox x hx) (hprox y hy)
    (by rw [hint]; exact hmτ) hr
  rw [hint] at i1 i2
  set g : (Fin q → ℝ) → ℝ := fun z => (x ⬝ᵥ z) * (y ⬝ᵥ z) - m with hg
  have hgm : Measurable g := by
    have : Continuous g := by simp only [hg, dotProduct]; fun_prop
    exact this.measurable
  have hind : iIndepFun (fun i => g ∘ U i) μ := hS.indep.comp (fun _ => g) fun _ => hgm
  have hid : ∀ i, IdentDistrib (g ∘ U i) (g ∘ U0) μ μ₀ := fun i => (hS.ident i).comp hgm
  have hmeas : ∀ i, AEMeasurable (g ∘ U i) μ := fun i => (hid i).aemeasurable_fst
  have e1 : ∀ ω, r * n * (x ⬝ᵥ (errM μ₀ U0 U ω *ᵥ y)) = r * (∑ i, g ∘ U i) ω := by
    intro ω
    rw [mul_assoc, n_mul_errM hn, Finset.sum_apply]
    rfl
  simp only [e1]
  have hmgf := hind.mgf_sum₀ (t := r) hmeas Finset.univ
  simp only [mgf_congr_of_identDistrib _ _ (hid _) r, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hmgf
  have hpos : ∀ ω, 0 ≤ Real.exp (r * (∑ i, g ∘ U i) ω) := fun _ => (Real.exp_pos _).le
  have hInt : Integrable (fun ω => Real.exp (r * (∑ i, g ∘ U i) ω)) μ := by
    by_contra hc
    have h2 : mgf (∑ i, g ∘ U i) μ r = 0 := integral_undef hc
    have h3 : 0 < mgf (g ∘ U0) μ₀ r := mgf_pos i1
    rw [h2] at hmgf
    exact (pow_pos h3 n).ne hmgf
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hpos)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ∫ ω, Real.exp (r * (∑ i, g ∘ U i) ω) ∂μ = mgf (g ∘ U0) μ₀ r ^ n := hmgf
  rw [h4, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ mgf_nonneg i2 n

end Sample

end JepaIsotropy

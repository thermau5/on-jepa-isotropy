import JepaIsotropy.Structure

/-!
# Predictive isotropy, gauge choices and weight decay
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m p d : ℕ}

section Gauge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The covariance matrix. -/
noncomputable def cov {a : ℕ} (μ : Measure Ω) (X : Ω → Fin a → ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  Matrix.of fun i j => ∫ ω, (X ω i - ∫ ω', X ω' i ∂μ) * (X ω j - ∫ ω', X ω' j ∂μ) ∂μ

/-- `Cov(A X) = A E[X Xᵀ] Aᵀ` when `E X = 0`. -/
lemma cov_mulVec [IsProbabilityMeasure μ] {a b : ℕ} {X : Ω → Fin b → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (h0 : ∀ j, ∫ ω, X ω j ∂μ = 0)
    (A : Matrix (Fin a) (Fin b) ℝ) :
    cov μ (fun ω => A *ᵥ X ω) = A * moment μ X X * Aᵀ := by
  have hint : ∀ j, Integrable (fun ω => X ω j) μ := fun j => (hX j).integrable (by norm_num)
  have hmean : ∀ i, ∫ ω, (A *ᵥ X ω) i ∂μ = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
    simp [integral_const_mul, h0]
  have hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) μ := fun i j =>
    (hX i).integrable_mul (hX j)
  ext i j
  simp only [cov, Matrix.of_apply, hmean, sub_zero]
  have hpt : ∀ ω, (A *ᵥ X ω) i * (A *ᵥ X ω) j
      = ∑ l, ∑ k, A i k * A j l * (X ω k * X ω l) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [hpt]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => (hXX k l).const_mul _]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, moment, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hXX k l).const_mul _]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring

/-- **Lemma 4.1 (predictive isotropy).**  `X` is the whitened context, so `E[X Xᵀ] = I`.  The covariance of
`T X` acts as a multiple of the identity on the range of `T` iff the first `d` eigenvalues of
`H` are equal. -/
theorem predictive_isotropy_iff [IsProbabilityMeasure μ] {T : Matrix (Fin m) (Fin p) ℝ}
    {X : Ω → Fin p → ℝ} (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (h0 : ∀ j, ∫ ω, X ω j ∂μ = 0)
    (hI : moment μ X X = 1) (hr : T.rank = d) (c : ℝ) :
    (∀ x, cov μ (fun ω => T *ᵥ X ω) *ᵥ (T *ᵥ x) = c • (T *ᵥ x)) ↔ ∀ i < d, lam T i = c := by
  have hcov : cov μ (fun ω => T *ᵥ X ω) = T * Tᵀ := by rw [cov_mulVec hX h0, hI, Matrix.mul_one]
  have hdp : d ≤ p := by rw [← hr]; simpa using T.rank_le_width
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have hiff : (∀ x, cov μ (fun ω => T *ᵥ X ω) *ᵥ (T *ᵥ x) = c • (T *ᵥ x))
      ↔ T * gram T = c • T := by
    have e : ∀ x, (T * Tᵀ) *ᵥ (T *ᵥ x) = (T * gram T) *ᵥ x := fun x => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gram]
    rw [hcov]
    constructor
    · intro h
      refine Matrix.mulVec_injective (funext fun x => ?_)
      rw [← e, h x, Matrix.smul_mulVec]
    · intro h x
      rw [e, h, Matrix.smul_mulVec]
  rw [hiff]
  constructor
  · intro h i hi
    have h1 : gram T * gram T = c • gram T := by
      have h2 := congrArg (fun A => Tᵀ * A) h
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc] at h2
      exact h2
    have e1 : Vᵀ * gram T * V = Matrix.diagonal fun i : Fin p => lam T i := by
      rw [hV.spec, show Vᵀ * (V * Matrix.diagonal (fun i : Fin p => lam T i) * Vᵀ) * V
        = (Vᵀ * V) * Matrix.diagonal (fun i : Fin p => lam T i) * (Vᵀ * V) by
          simp only [Matrix.mul_assoc], hV.orth, Matrix.one_mul, Matrix.mul_one]
    have e2 : Vᵀ * (gram T * gram T) * V
        = Matrix.diagonal fun i : Fin p => lam T i * lam T i := by
      rw [← Matrix.diagonal_mul_diagonal, ← e1,
        show Vᵀ * gram T * V * (Vᵀ * gram T * V) = Vᵀ * gram T * (V * Vᵀ) * gram T * V by
          simp only [Matrix.mul_assoc], hV.orth', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, e1] at e2
    have h4 := congrFun (congrFun e2 ⟨i, by omega⟩) ⟨i, by omega⟩
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul] at h4
    exact (mul_right_cancel₀ (lam_pos_of_lt_rank (by omega)).ne' h4).symm
  · intro h
    have h1 : gram T = c • topProj V d := by
      rw [hV.spec, topProj, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 3
      funext i
      by_cases hi : (i : ℕ) < d
      · simp [hi, h i hi]
      · simp [hi, lam_eq_zero_of_rank_le hr.le (not_lt.1 hi)]
    rw [h1, Matrix.mul_smul, mul_topProj_of_rank_le hV hr.le]

/-- The first `d` columns of `V`. -/
def cols (V : Matrix (Fin p) (Fin p) ℝ) (hd : d ≤ p) : Matrix (Fin p) (Fin d) ℝ :=
  V.submatrix id (Fin.castLE hd)

lemma cols_orth {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (hd : d ≤ p) :
    (cols V hd)ᵀ * cols V hd = 1 := by
  ext i j
  have h := congrFun (congrFun hV (Fin.castLE hd i)) (Fin.castLE hd j)
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply]
  simpa [cols, Matrix.one_apply, Fin.ext_iff] using h

lemma cols_mul_transpose (V : Matrix (Fin p) (Fin p) ℝ) (hd : d ≤ p) :
    cols V hd * (cols V hd)ᵀ = topProj V d := by
  ext i j
  rw [Matrix.mul_apply, topProj, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, cols, Matrix.submatrix_apply, id]
  refine Finset.sum_of_injOn (Fin.castLE hd) (Fin.castLE_injective hd).injOn
    (fun _ _ => by simp) (fun k _ hk => ?_) (fun l _ => by simp)
  have : ¬ (k : ℕ) < d := fun hlt => hk ⟨⟨k, hlt⟩, by simp, Fin.ext rfl⟩
  simp [this]

variable {Z : Ω → Fin p → ℝ} {R V : Matrix (Fin p) (Fin p) ℝ}

/-- The encoder `Λ_G = G ∘ V_dᵀ Σ_ZZ^{-1/2}`. -/
noncomputable def encoder (G : (Fin d → ℝ) → Fin d → ℝ) (V R : Matrix (Fin p) (Fin p) ℝ)
    (hd : d ≤ p) (z : Fin p → ℝ) : Fin d → ℝ := G (((cols V hd)ᵀ * R⁻¹) *ᵥ z)

/-- The predictor `F_G = U S ∘ G⁻¹`, where `U S = T V_d`. -/
def predictor (Ginv : (Fin d → ℝ) → Fin d → ℝ) (T : Matrix (Fin m) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (hd : d ≤ p) (u : Fin d → ℝ) : Fin m → ℝ :=
  (T * cols V hd) *ᵥ Ginv u

/-- **Lemma 4.4 (gauge invariance of the rank-`d` optimum).** -/
theorem gauge_invariance (T : Matrix (Fin m) (Fin p) ℝ) (hd : d ≤ p)
    {G Ginv : (Fin d → ℝ) → Fin d → ℝ}
    (hG : ∀ᵐ ω ∂μ, Ginv (G (((cols V hd)ᵀ * R⁻¹) *ᵥ Z ω)) = ((cols V hd)ᵀ * R⁻¹) *ᵥ Z ω) :
    ∀ᵐ ω ∂μ, predictor Ginv T V hd (encoder G V R hd (Z ω)) = rrr T V R d *ᵥ Z ω := by
  filter_upwards [hG] with ω h
  rw [predictor, encoder, h, Matrix.mulVec_mulVec, rrr, trunc, ← cols_mul_transpose V hd]
  simp only [Matrix.mul_assoc]

/-- **Theorem 4.5 (subsumption of covariance isotropy).** -/
theorem subsumes_cov_isotropy [IsProbabilityMeasure μ] (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (h0 : ∀ j, ∫ ω, Z ω j ∂μ = 0) (hR : IsUnit R.det) (hRR : R * Rᵀ = moment μ Z Z)
    (hV : Vᵀ * V = 1) (hd : d ≤ p) {O : Matrix (Fin d) (Fin d) ℝ} (hO : O * Oᵀ = 1) :
    cov μ (fun ω => encoder (fun u => O *ᵥ u) V R hd (Z ω)) = 1 := by
  have e : (fun ω => encoder (fun u => O *ᵥ u) V R hd (Z ω))
      = fun ω => (O * ((cols V hd)ᵀ * R⁻¹)) *ᵥ Z ω := by
    funext ω
    rw [encoder, Matrix.mulVec_mulVec]
  have hw : R⁻¹ * (R * Rᵀ) * (R⁻¹)ᵀ = 1 := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hR, Matrix.transpose_one]
  rw [e, cov_mulVec hZ h0, ← hRR, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose,
    show O * ((cols V hd)ᵀ * R⁻¹) * (R * Rᵀ) * ((R⁻¹)ᵀ * cols V hd * Oᵀ)
      = O * ((cols V hd)ᵀ * (R⁻¹ * (R * Rᵀ) * (R⁻¹)ᵀ) * cols V hd) * Oᵀ by
        simp only [Matrix.mul_assoc], hw, Matrix.mul_one, cols_orth hV, Matrix.mul_one, hO]

end Gauge

/-! ### Weight decay -/

section WeightDecay

/-- The objective of weight-decayed training. -/
noncomputable def wdObjective {n : ℕ} (K : ℕ) (Ys : Fin n → Fin m → ℝ) (Zt : Fin n → Fin p → ℝ)
    (Reg : Matrix (Fin m) (Fin p) ℝ → ℝ) (β : ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  (1 / (n * K) * ∑ i, nsq (Ys i - (W * A) *ᵥ Zt i) + Reg (W * A))
    + β / 2 * (frobSq W + frobSq A)

/-- At a stationary point every directional derivative vanishes. -/
def IsStationary (J : Matrix (Fin m) (Fin d) ℝ → Matrix (Fin d) (Fin p) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin d) (Fin p) ℝ) : Prop :=
  ∀ DW DA, HasDerivAt (fun t : ℝ => J (W + t • DW) (A + t • DA)) 0 0

lemma frobSq_line {a b : ℕ} (A D : Matrix (Fin a) (Fin b) ℝ) :
    HasDerivAt (fun t : ℝ => frobSq (A + t • D)) (2 * (Aᵀ * D).trace) 0 := by
  have e : ∀ t : ℝ, frobSq (A + t • D)
      = frobSq A + t * (2 * (Aᵀ * D).trace) + t ^ 2 * frobSq D := by
    intro t
    have h : (Aᵀ * D).trace = ∑ i, ∑ j, A i j * D i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [h]
    simp only [frobSq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (Aᵀ * D).trace)).const_add (frobSq A)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (frobSq D)
  simpa using h1.fun_add h2

/-- A stationary point balances the two factors: `Wᵀ W = Ã Ãᵀ`. -/
theorem balanced_of_stationary {F : Matrix (Fin m) (Fin p) ℝ → ℝ} (hF : Differentiable ℝ F)
    {β : ℝ} (hβ : 0 < β) {W : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin d) (Fin p) ℝ}
    (h : IsStationary (fun W A => F (W * A) + β / 2 * (frobSq W + frobSq A)) W A) :
    Wᵀ * W = A * Aᵀ := by
  have key : ∀ X : Matrix (Fin d) (Fin d) ℝ, ((Wᵀ * W - A * Aᵀ) * X).trace = 0 := by
    intro X
    have hpath : ∀ t : ℝ, (W + t • (W * X)) * (A + t • (-(X * A)))
        = W * A - t ^ 2 • (W * X * (X * A)) := by
      intro t
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        Matrix.mul_assoc]
      module
    have hp1 : HasDerivAt (fun t : ℝ => W * A - t ^ 2 • (W * X * (X * A))) 0 0 := by
      have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (W * X * (X * A))).const_sub (W * A)
      simpa using h1
    have hF1 : HasDerivAt (fun t : ℝ => F ((W + t • (W * X)) * (A + t • (-(X * A))))) 0 0 := by
      simp only [hpath]
      have h2 := (hF (W * A - (0 : ℝ) ^ 2 • (W * X * (X * A)))).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hp1
      simpa [Function.comp_def] using h2
    have h3 := hF1.add (((frobSq_line W (W * X)).add
      (frobSq_line A (-(X * A)))).const_mul (β / 2))
    have h4 := (h (W * X) (-(X * A))).unique h3
    have e1 : (Wᵀ * (W * X)).trace = (Wᵀ * W * X).trace := by rw [Matrix.mul_assoc]
    have e2 : (Aᵀ * -(X * A)).trace = -(A * Aᵀ * X).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.trace_mul_comm]
    rw [e1, e2] at h4
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have h5 : β * ((Wᵀ * W * X).trace - (A * Aᵀ * X).trace) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hβ.ne'
  have h1 := key (Wᵀ * W - A * Aᵀ)ᵀ
  rw [Matrix.trace_mul_comm, ← frobSq_eq_trace] at h1
  refine sub_eq_zero.1 ?_
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _).1 h1 i (mem_univ _)
  exact (pow_eq_zero_iff two_ne_zero).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2 j (mem_univ _))

lemma loss_differentiable {n : ℕ} (c : ℝ) (Ys : Fin n → Fin m → ℝ) (Zt : Fin n → Fin p → ℝ) :
    Differentiable ℝ fun M : Matrix (Fin m) (Fin p) ℝ => c * ∑ i, nsq (Ys i - M *ᵥ Zt i) := by
  have hent : ∀ (k : Fin m) (j : Fin p),
      Differentiable ℝ fun M : Matrix (Fin m) (Fin p) ℝ => M k j := fun k j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ k j)).differentiable
  simp only [nsq, Pi.sub_apply, Matrix.mulVec, dotProduct]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Fin p → ℝ}

/-- **Proposition 4.8 (isotropy under weight decay).**  `Cov(A Z)` is the Gram matrix of `Ãᵀ`, its ordered
eigenvalues are the singular values of `W Ã`, and it equals `s I` iff these are all `s`. -/
theorem weight_decay_isotropy [IsProbabilityMeasure μ] (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (h0 : ∀ j, ∫ ω, Z ω j ∂μ = 0) {R : Matrix (Fin p) (Fin p) ℝ}
    (hRR : R * Rᵀ = moment μ Z Z) {n : ℕ} (K : ℕ) (Ys : Fin n → Fin m → ℝ)
    (Zt : Fin n → Fin p → ℝ) {Reg : Matrix (Fin m) (Fin p) ℝ → ℝ} (hReg : Differentiable ℝ Reg)
    {β : ℝ} (hβ : 0 < β) {W : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin d) (Fin p) ℝ}
    (h : IsStationary (wdObjective K Ys Zt Reg β) W (A * R)) :
    cov μ (fun ω => A *ᵥ Z ω) = gram (A * R)ᵀ ∧
      (∀ i, lam (A * R)ᵀ i = sing (W * (A * R)) i) ∧
      ∀ s : ℝ, 0 < s → (cov μ (fun ω => A *ᵥ Z ω) = s • 1 ↔
        ∀ i < d, sing (W * (A * R)) i = s) := by
  have hb : Wᵀ * W = A * R * (A * R)ᵀ :=
    balanced_of_stationary (F := fun M => 1 / (n * K) * ∑ i, nsq (Ys i - M *ᵥ Zt i) + Reg M)
      ((loss_differentiable _ Ys Zt).add hReg) hβ h
  have hcov : cov μ (fun ω => A *ᵥ Z ω) = gram (A * R)ᵀ := by
    rw [cov_mulVec hZ h0, ← hRR, gram, Matrix.transpose_transpose, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  set At := A * R with hAt
  have heig : ∀ i, lam Atᵀ i = sing (W * At) i := by
    intro i
    rw [lam_transpose]
    by_cases hi : i < p
    · obtain ⟨V, hV⟩ := exists_isRightSVD At
      have hg : gram (W * At)
          = V * Matrix.diagonal (fun j : Fin p => lam At j * lam At j) * Vᵀ := by
        have e : gram (W * At) = gram At * gram At := by
          simp only [gram, Matrix.transpose_mul]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hb]
          simp only [Matrix.mul_assoc]
        rw [e, hV.spec]
        exact spec_mul hV.orth _ _
      have h1 := lam_eq_of_spec hV.orth (a := fun j => lam At j * lam At j)
        (fun a b hab => mul_self_le_mul_self (lam_nonneg _ _) (lam_antitone At hab))
        (fun j => mul_self_nonneg _) hg i hi
      rw [sing, h1, Real.sqrt_mul_self (lam_nonneg _ _)]
    · simp [sing, lam, hi]
  refine ⟨hcov, heig, fun s hs => ?_⟩
  rw [hcov]
  constructor
  · intro hs1 i hi
    rw [← heig]
    refine lam_eq_of_spec (U := 1) (by simp) (a := fun _ => s) antitone_const (fun _ => hs.le)
      ?_ i hi
    rw [hs1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_one_eq_diagonal]
  · intro hall
    obtain ⟨V, hV⟩ := exists_isRightSVD Atᵀ
    rw [hV.spec, show (fun i : Fin d => lam Atᵀ i) = fun _ => s from
      funext fun i => by rw [heig, hall i i.2], ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hV.orth']

end WeightDecay

end JepaIsotropy

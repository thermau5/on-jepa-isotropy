import JepaIsotropy.Expansion

/-!
# The expected risk depends only on the spectrum

`r_n(L T R) = r_n(T)` for orthogonal `L` and `R` (Appendix C.10), so `r_n(T)` equals the risk of the
diagonal matrix `diagT l` with the same spectrum `l`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n d : ℕ}

/-! ### The truncation at a Gaussian perturbation -/

/-- The best approximation of `M + √v G` is unique almost surely. -/
lemma ae_differentiable_shift (r : ℕ) (M : Vec m p) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ g ∂(stdGaussian (Vec m p)), DifferentiableAt ℝ (pot (lowRank r)) (M + c • g) := by
  have h1 : ∀ᵐ x ∂(volume : Measure (Vec m p)), DifferentiableAt ℝ (pot (lowRank r)) x := by
    filter_upwards [(Metric.lipschitz_infDist_pt (lowRank r : Set (Vec m p))).ae_differentiableAt
      (μ := volume)] with x hx
    have h1 : DifferentiableAt ℝ (fun y : Vec m p => ‖y‖ ^ 2) x := differentiableAt_id.norm_sq ℝ
    have h2 : DifferentiableAt ℝ (fun y : Vec m p => Metric.infDist y (lowRank r) ^ 2) x := hx.pow 2
    have h3 : DifferentiableAt ℝ
        (fun y : Vec m p => ‖y‖ ^ 2 - Metric.infDist y (lowRank r) ^ 2) x := h1.sub h2
    unfold pot
    simpa only [div_eq_mul_inv] using h3.mul_const (2 : ℝ)⁻¹
  refine stdGaussian_absolutelyContinuous.ae_le ?_
  have hq : Measure.QuasiMeasurePreserving (fun g : Vec m p => M + c • g) volume volume :=
    (measurePreserving_add_left volume M).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec m p)) hc)
  exact (Measure.QuasiMeasurePreserving.tendsto_ae hq).eventually h1

lemma IsBest.right_orthogonal {r : ℕ} {x y : Vec m p} (h : IsBest (lowRank r) x y)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    IsBest (lowRank r) (lr (1 : Matrix (Fin m) (Fin m) ℝ) O x)
      (lr (1 : Matrix (Fin m) (Fin m) ℝ) O y) := by
  have h1 : IsBest (lowRank r) (ofM (toM x)) (ofM (toM y)) := h
  have hO' : (Oᵀ)ᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hO
  have h2 := h1.transpose.orthogonal hO'
  have h3 : IsBest (lowRank r) (ofM (Oᵀ * (toM x)ᵀ)) (ofM (Oᵀ * (toM y)ᵀ)) := by
    have e : ∀ w : Vec m p, lmul Oᵀ (ofM (toM w)ᵀ) = ofM (Oᵀ * (toM w)ᵀ) := fun w => by
      have : toM (lmul Oᵀ (ofM (toM w)ᵀ)) = Oᵀ * (toM w)ᵀ := by rw [toM_lmul, toM_ofM]
      exact congrArg ofM this
    rwa [e, e] at h2
  have h4 := h3.transpose
  have e : ∀ w : Vec m p, ofM (Oᵀ * (toM w)ᵀ)ᵀ = lr (1 : Matrix (Fin m) (Fin m) ℝ) O w := by
    intro w
    have : (Oᵀ * (toM w)ᵀ)ᵀ = toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) O w) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, toM_lr,
        Matrix.one_mul]
    exact congrArg ofM this
  rwa [e, e] at h4

lemma norm_right_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (x : Vec m p) :
    ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) O x‖ = ‖x‖ := by
  have hO' : (Oᵀ)ᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hO
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h := frobSq_mul_frame hO' (toM x)
  rw [Matrix.transpose_transpose] at h
  rw [norm_sq_eq, norm_sq_eq, toM_lr, Matrix.one_mul, h]

/-- An isometry of the space of matrices does not change a Gaussian average. -/
lemma lintegral_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : E →L[ℝ] E)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : E → ENNReal) :
    ∫⁻ x, f (φ x) ∂(stdGaussian E) = ∫⁻ x, f x ∂(stdGaussian E) := by
  let ψ : E →ₗᵢ[ℝ] E := ⟨φ.toLinearMap, hφ⟩
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective ψ
    (LinearMap.surjective_of_injective ψ.injective)
  have h : MeasurePreserving e (stdGaussian E) (stdGaussian E) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  exact h.lintegral_comp_emb e.toHomeomorph.measurableEmbedding f

/-! ### Rotations of the output -/

lemma condRisk_left {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = 1) (T : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    condRisk t (L * T) Q v = condRisk t T Q v := by
  have hs : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  unfold condRisk
  rw [← lintegral_isometry (lmul L : Vec m p →L[ℝ] Vec m p) (norm_lmul_orth hL)]
  refine lintegral_congr_ae ?_
  have e0 : ofM (L * T * CFC.sqrt Q) = lmul L (ofM (T * CFC.sqrt Q)) := by
    have : toM (lmul L (ofM (T * CFC.sqrt Q))) = L * T * CFC.sqrt Q := by
      rw [toM_lmul, toM_ofM, Matrix.mul_assoc]
    exact (congrArg ofM this).symm
  have h2 := (lintegral_isometry (lmul L : Vec m p →L[ℝ] Vec m p) (norm_lmul_orth hL)
    (fun _ => 0)).symm
  have hd1 := ae_differentiable_shift d (ofM (T * CFC.sqrt Q)) hs
  have hd2 : ∀ᵐ g ∂(stdGaussian (Vec m p)), DifferentiableAt ℝ (pot (lowRank d))
      (lmul L (ofM (T * CFC.sqrt Q)) + √v • (lmul L g : Vec m p)) := by
    have h3 := ae_differentiable_shift d (lmul L (ofM (T * CFC.sqrt Q)) : Vec m p) hs
    rw [← map_lmul_orth (p := p) hL] at h3
    exact ae_of_ae_map (ContinuousLinearMap.continuous _).measurable.aemeasurable h3
  filter_upwards [hd2] with g hg
  have e1 : lmul L (ofM (T * CFC.sqrt Q)) + √v • (lmul L g : Vec m p)
      = lmul L (ofM (T * CFC.sqrt Q) + √v • g) := by rw [map_add, map_smul]
  rw [e0]
  rw [e1] at hg ⊢
  have e2 : t (lmul L (ofM (T * CFC.sqrt Q) + √v • g)) = lmul L (t (ofM (T * CFC.sqrt Q) + √v • g)) :=
    (ht _).unique ((ht _).orthogonal hL) hg
  rw [e2, ← map_sub]
  have e3 : ∀ w : Vec m p, lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹ (lmul L w)
      = lmul L (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹ w) := by
    intro w
    have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹ (lmul L w))
        = toM (lmul L (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹ w)) := by
      rw [toM_lr, toM_lmul, toM_lmul, toM_lr, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
    exact congrArg ofM this
  rw [e3, norm_lmul_orth hL]

/-! ### Rotations of the input -/

/-- `z k ↦ Rᵀ z k` for every row. -/
noncomputable def rotRow (R : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ x

lemma rotRow_apply (R : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    rotRow R x i = ∑ j, R j i * x j := by
  simp [rotRow, Matrix.mulVec, dotProduct, Matrix.ofLp_toEuclideanCLM]

lemma dataM_rot (R : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → EuclideanSpace ℝ (Fin p)) :
    dataM (fun k => rotRow R (z k)) = dataM z * R := by
  ext k i
  simp only [dataM, Matrix.of_apply, rotRow_apply, Matrix.mul_apply, mul_comm]

lemma gramOf_rot (R : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → EuclideanSpace ℝ (Fin p)) :
    gramOf (fun k => rotRow R (z k)) = Rᵀ * gramOf z * R := by
  rw [gramOf, gramOf, dataM_rot, gram, gram, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

lemma norm_rotRow {R : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖rotRow R x‖ = ‖x‖ := by
  have hR' : (Rᵀ)ᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hR
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h := nsq_orth hR' x.ofLp
  have e : (rotRow R x).ofLp = Rᵀ *ᵥ x.ofLp := by simp [rotRow, Matrix.ofLp_toEuclideanCLM]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change nsq (rotRow R x).ofLp = nsq x.ofLp
  rw [e, h]

/-- The law of the data does not change under a rotation of the input. -/
lemma lintegral_rows_rot {R : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1)
    (f : (Fin n → EuclideanSpace ℝ (Fin p)) → ENNReal) :
    ∫⁻ z, f (fun k => rotRow R (z k)) ∂(rows n p) = ∫⁻ z, f z ∂(rows n p) := by
  let ψ : EuclideanSpace ℝ (Fin p) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ : EuclideanSpace ℝ (Fin p) →L[ℝ] _).toLinearMap,
      norm_rotRow hR⟩
  let e : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearIsometryEquiv.ofSurjective ψ (LinearMap.surjective_of_injective ψ.injective)
  let e' : EuclideanSpace ℝ (Fin p) ≃ᵐ EuclideanSpace ℝ (Fin p) := e.toHomeomorph.toMeasurableEquiv
  have h1 : MeasurePreserving e' (stdGaussian (EuclideanSpace ℝ (Fin p))) (stdGaussian _) :=
    ⟨e'.measurable, stdGaussian_map e⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => e')
      (rows n p) (rows n p) := by
    unfold rows
    exact measurePreserving_pi _ _ fun _ => h1
  exact h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f

lemma sqrt_conj {R Q : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1) (hQ : 0 ≤ Q) :
    CFC.sqrt (Rᵀ * Q * R) = Rᵀ * CFC.sqrt Q * R := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hc : ∀ A : Matrix (Fin p) (Fin p) ℝ, 0 ≤ A → 0 ≤ Rᵀ * A * R := by
    intro A hA
    have h := hA.posSemidef.conjTranspose_mul_mul_same R
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.nonneg
  refine CFC.sqrt_unique ?_ (hc _ (CFC.sqrt_nonneg Q))
  calc Rᵀ * CFC.sqrt Q * R * (Rᵀ * CFC.sqrt Q * R)
      = Rᵀ * CFC.sqrt Q * (R * Rᵀ) * CFC.sqrt Q * R := by simp only [Matrix.mul_assoc]
    _ = Rᵀ * (CFC.sqrt Q * CFC.sqrt Q) * R := by
        rw [hR', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [root_mul hQ]

lemma condRisk_right {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1) (T : Matrix (Fin m) (Fin p) ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : 0 ≤ Q) {v : ℝ} (hv : 0 < v) :
    condRisk t (T * R) (Rᵀ * Q * R) v = condRisk t T Q v := by
  have hs : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hRt : (Rᵀ)ᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hR'
  unfold condRisk
  rw [sqrt_conj hR hQ]
  set S := CFC.sqrt Q with hS
  rw [← lintegral_isometry (lr (1 : Matrix (Fin m) (Fin m) ℝ) R : Vec m p →L[ℝ] Vec m p)
    (norm_right_orth hR)]
  refine lintegral_congr_ae ?_
  have e0 : ofM (T * R * (Rᵀ * S * R)) = lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S)) := by
    have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S))) = T * R * (Rᵀ * S * R) := by
      rw [toM_lr, toM_ofM, Matrix.one_mul]
      calc T * S * R = T * (R * Rᵀ) * S * R := by rw [hR', Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    exact (congrArg ofM this).symm
  have hmap : (stdGaussian (Vec m p)).map (lr (1 : Matrix (Fin m) (Fin m) ℝ) R)
      = stdGaussian (Vec m p) := by
    refine map_coisometry _ fun x => ?_
    rw [adjoint_lr, Matrix.transpose_one]
    exact norm_right_orth hRt x
  have hd2 : ∀ᵐ g ∂(stdGaussian (Vec m p)), DifferentiableAt ℝ (pot (lowRank d))
      (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S))
        + √v • (lr (1 : Matrix (Fin m) (Fin m) ℝ) R g : Vec m p)) := by
    have h3 := ae_differentiable_shift d
      (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S)) : Vec m p) hs
    rw [← hmap] at h3
    exact ae_of_ae_map (ContinuousLinearMap.continuous _).measurable.aemeasurable h3
  have hinv : (Rᵀ * S * R)⁻¹ = Rᵀ * S⁻¹ * R := by
    have h1 : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hR
    have h2 : (Rᵀ)⁻¹ = R := Matrix.inv_eq_left_inv hR'
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, h1, h2, Matrix.mul_assoc]
  filter_upwards [hd2] with g hg
  have e1 : lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S))
      + √v • (lr (1 : Matrix (Fin m) (Fin m) ℝ) R g : Vec m p)
      = lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S) + √v • g) := by rw [map_add, map_smul]
  rw [e0]
  rw [e1] at hg ⊢
  have e2 : t (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (ofM (T * S) + √v • g))
      = lr (1 : Matrix (Fin m) (Fin m) ℝ) R (t (ofM (T * S) + √v • g)) :=
    (ht _).unique ((ht _).right_orthogonal hR) hg
  rw [e2, ← map_sub, hinv]
  have e3 : ∀ w : Vec m p, lr (1 : Matrix (Fin m) (Fin m) ℝ) (Rᵀ * S⁻¹ * R)
        (lr (1 : Matrix (Fin m) (Fin m) ℝ) R w)
      = lr (1 : Matrix (Fin m) (Fin m) ℝ) R (lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹ w) := by
    intro w
    have : toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) (Rᵀ * S⁻¹ * R)
        (lr (1 : Matrix (Fin m) (Fin m) ℝ) R w))
        = toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) R (lr (1 : Matrix (Fin m) (Fin m) ℝ) S⁻¹ w)) := by
      simp only [toM_lr, Matrix.one_mul]
      calc toM w * R * (Rᵀ * S⁻¹ * R) = toM w * (R * Rᵀ) * S⁻¹ * R := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR', Matrix.mul_one]
    exact congrArg ofM this
  rw [e3, norm_right_orth hR]

/-- **`r_n(L T R) = r_n(T)`.** -/
theorem expRisk_orth {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = 1) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : Rᵀ * R = 1) (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) {v : ℝ} (hv : 0 < v) :
    expRisk t (L * T * R) n v = expRisk t T n v := by
  unfold expRisk
  rw [← lintegral_rows_rot hR]
  refine lintegral_congr fun z => ?_
  rw [gramOf_rot, condRisk_right ht hR _ (gramOf_nonneg z) hv, condRisk_left ht hL _ _ hv]

/-! ### Diagonal representatives -/

/-- Two matrices with the same Gram matrix differ by an orthogonal matrix on the left. -/
lemma exists_orth_of_gram_eq {A B : Matrix (Fin m) (Fin p) ℝ} (h : gram A = gram B) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ, Lᵀ * L = 1 ∧ A = L * B := by
  let a := Matrix.toEuclideanLin A
  let b := Matrix.toEuclideanLin B
  have hab : ∀ x, ‖a x‖ = ‖b x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h1 := nsq_mulVec A x.ofLp
    have h2 := nsq_mulVec B x.ofLp
    rw [h, ← h2] at h1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact h1
  have hker : LinearMap.ker b ≤ LinearMap.ker a := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, hab, hx, norm_zero]
  -- the isometry `B x ↦ A x` on the range of `B`
  obtain ⟨f, hf⟩ : ∃ f : LinearMap.range b →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x, f ⟨b x, LinearMap.mem_range_self b x⟩ = a x := by
    let q := (LinearMap.ker b).liftQ a hker
    refine ⟨q.comp b.quotKerEquivRange.symm.toLinearMap, fun x => ?_⟩
    have : b.quotKerEquivRange.symm ⟨b x, LinearMap.mem_range_self b x⟩
        = (LinearMap.ker b).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
    exact Submodule.liftQ_apply _ _ _
  let g : LinearMap.range b →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := ⟨f, by
    rintro ⟨_, x, rfl⟩
    rw [hf, hab]; rfl⟩
  let G := g.extend
  have hG : ∀ x, G (b x) = a x := fun x => by
    have := g.extend_apply ⟨b x, LinearMap.mem_range_self b x⟩
    exact this.trans (hf x)
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm G.toLinearMap
  have hL : ∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin L x = G x := fun x => by
    simp only [L, LinearEquiv.apply_symm_apply]; rfl
  have hLv : ∀ x : Fin m → ℝ, L *ᵥ x = (G (WithLp.toLp 2 x)).ofLp := fun x => by
    rw [← hL]; rfl
  refine ⟨L, ?_, ?_⟩
  · -- `G` keeps norms, hence inner products
    have hin : ∀ x y : Fin m → ℝ, (L *ᵥ x) ⬝ᵥ (L *ᵥ y) = x ⬝ᵥ y := by
      intro x y
      have h1 := G.inner_map_map (WithLp.toLp 2 y) (WithLp.toLp 2 x)
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [hLv] using h1
    ext i j
    have h1 := hin (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one, dotProduct_single] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simpa [dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, hLv]
    have := hG (WithLp.toLp 2 (Pi.single j 1))
    exact (congrArg WithLp.ofLp this).symm

/-- The `m × p` matrix with `√(l i)` at `(i, i)` for `i < d`. -/
noncomputable def diagT (m p : ℕ) {d : ℕ} (l : Fin d → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => if h : (i : ℕ) = j ∧ (i : ℕ) < d then √(l ⟨i, h.2⟩) else 0

lemma gram_diagT (hdm : d ≤ m) {l : Fin d → ℝ} (hl : ∀ i, 0 ≤ l i) :
    gram (diagT m p l) = Matrix.diagonal fun j : Fin p => if h : (j : ℕ) < d then l ⟨j, h⟩ else 0 := by
  ext i j
  rw [gram, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, diagT, Matrix.of_apply]
  by_cases hi : (i : ℕ) < d
  · rw [Finset.sum_eq_single (⟨i, hi.trans_le hdm⟩ : Fin m)]
    · by_cases hij : i = j
      · subst hij
        simp [hi, Real.mul_self_sqrt (hl _)]
      · have : ¬ (i : ℕ) = j := fun h => hij (Fin.ext h)
        simp [hij, this]
    · intro k _ hk
      have : ¬ (k : ℕ) = i := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  · have hz : ∀ k : Fin m, ¬ ((k : ℕ) = i ∧ (k : ℕ) < d) := fun k h => hi (h.1 ▸ h.2)
    simp [hz, hi]

lemma rank_diagT_le (l : Fin d → ℝ) : (diagT m p l).rank ≤ d := by
  have e : diagT m p l
      = (Matrix.of fun (i : Fin m) (k : Fin d) => if (i : ℕ) = k then √(l k) else 0)
        * (Matrix.of fun (k : Fin d) (j : Fin p) => if (k : ℕ) = j then (1 : ℝ) else 0) := by
    ext i j
    simp only [diagT, Matrix.of_apply, Matrix.mul_apply]
    by_cases hi : (i : ℕ) < d
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
      · by_cases hij : (i : ℕ) = j
        · have hj : (j : ℕ) < d := hij ▸ hi
          simp [hij, hj]
        · simp [hij]
      · intro k _ hk
        have : ¬ (i : ℕ) = k := fun h => hk (Fin.ext h.symm)
        simp [this]
      · simp
    · have : ∀ k : Fin d, ¬ (i : ℕ) = k := fun k h => hi (h ▸ k.2)
      simp [this, hi]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width _)

/-- **`r_n(T)` depends only on the spectrum of `Tᵀ T`.** -/
theorem expRisk_spectrum (hdm : d ≤ m) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank ≤ d)
    (n : ℕ) {v : ℝ} (hv : 0 < v) :
    expRisk t T n v = expRisk t (diagT m p fun i : Fin d => lam T i) n v := by
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have hg : gram (T * V) = gram (diagT m p fun i : Fin d => lam T i) := by
    rw [gram_diagT hdm fun i => lam_nonneg T i]
    have h1 : gram (T * V) = Vᵀ * gram T * V := by
      rw [gram, gram, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, hV.spec]
    have h2 : Vᵀ * (V * Matrix.diagonal (fun i : Fin p => lam T i) * Vᵀ) * V
        = (Vᵀ * V) * Matrix.diagonal (fun i : Fin p => lam T i) * (Vᵀ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hV.orth, Matrix.one_mul, Matrix.mul_one]
    congr 1
    funext j
    by_cases hj : (j : ℕ) < d
    · simp [hj]
    · simp [hj, lam_eq_zero_of_rank_le hT (not_lt.1 hj)]
  obtain ⟨L, hL, hTV⟩ := exists_orth_of_gram_eq hg
  have hVt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hV.orth'
  have e : T = L * (diagT m p fun i : Fin d => lam T i) * Vᵀ := by
    rw [← hTV, Matrix.mul_assoc, hV.orth', Matrix.mul_one]
  conv_lhs => rw [e]
  exact expRisk_orth ht hL hVt _ n hv

/-- If one entry of the spectrum is below `c`, so is the `d`-th eigenvalue of `diagT l`. -/
lemma lam_diagT_le (hdm : d ≤ m) {l : Fin d → ℝ} (hl : ∀ i, 0 ≤ l i) (i : Fin d) :
    lam (diagT m p l) (d - 1) ≤ l i := by
  set C : Matrix (Fin m) (Fin p) ℝ := diagT m p (Function.update l i 0) with hC
  have hrank : C.rank ≤ d - 1 := by
    have e : C = (Matrix.of fun (a : Fin m) (k : {k : Fin d // k ≠ i}) =>
          if (a : ℕ) = k.1 then √(l k.1) else 0)
        * (Matrix.of fun (k : {k : Fin d // k ≠ i}) (j : Fin p) =>
          if (k.1 : ℕ) = j then (1 : ℝ) else 0) := by
      ext a j
      simp only [hC, diagT, Matrix.of_apply, Matrix.mul_apply]
      by_cases ha : (a : ℕ) < d ∧ (a : ℕ) ≠ i
      · have hne : (⟨a, ha.1⟩ : Fin d) ≠ i := fun h => ha.2 (congrArg Fin.val h)
        rw [Finset.sum_eq_single (⟨⟨a, ha.1⟩, hne⟩ : {k : Fin d // k ≠ i})]
        · by_cases hij : (a : ℕ) = j
          · have hj : (j : ℕ) < d := hij ▸ ha.1
            have hne' : (⟨j, hj⟩ : Fin d) ≠ i := fun h => ha.2 (hij.trans (congrArg Fin.val h))
            simp [hij, hj, Function.update_of_ne hne']
          · simp [hij]
        · intro k _ hk
          have : ¬ (a : ℕ) = k.1 := fun h => hk (Subtype.ext (Fin.ext h.symm))
          simp [this]
        · simp
      · have h0 : ∀ k : {k : Fin d // k ≠ i}, ¬ (a : ℕ) = k.1 := by
          intro k h
          refine ha ⟨h ▸ k.1.2, fun h' => k.2 (Fin.ext (h.symm.trans h'))⟩
        simp only [h0, ite_false, zero_mul, Finset.sum_const_zero]
        split_ifs with h1
        · have : (a : ℕ) = i := by by_contra h2; exact ha ⟨h1.2, h2⟩
          have h3 : (⟨a, h1.2⟩ : Fin d) = i := Fin.ext this
          rw [h3, Function.update_self, Real.sqrt_zero]
        · rfl
    rw [e]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    simp [Fintype.card_subtype_compl]
  have h1 := sing_le_norm_sub (T := diagT m p l) hrank
  have h2 : frobSq (diagT m p l - C) ≤ l i := by
    have hD : ∀ a b, (diagT m p l - C) a b
        = if (a : ℕ) = b ∧ (a : ℕ) = i then √(l i) else 0 := by
      intro a b
      simp only [Matrix.sub_apply, hC, diagT, Matrix.of_apply]
      by_cases hab : (a : ℕ) = b ∧ (a : ℕ) < d
      · by_cases hai : (a : ℕ) = i
        · have h3 : (⟨a, hab.2⟩ : Fin d) = i := Fin.ext hai
          rw [dite_eq_left hab, dite_eq_left hab, h3, Function.update_self, Real.sqrt_zero, sub_zero,
            ite_eq_left ⟨hab.1, hai⟩]
        · have h3 : (⟨a, hab.2⟩ : Fin d) ≠ i := fun h => hai (congrArg Fin.val h)
          rw [dite_eq_left hab, dite_eq_left hab, Function.update_of_ne h3, sub_self,
            ite_eq_right fun h => hai h.2]
      · rw [dite_eq_right hab, dite_eq_right hab, sub_zero, ite_eq_right]
        exact fun h => hab ⟨h.1, h.2 ▸ i.2⟩
    have hsum : ∀ a : Fin m, ∑ b : Fin p, (diagT m p l - C) a b ^ 2
        ≤ if (a : ℕ) = i then l i else 0 := by
      intro a
      simp only [hD]
      by_cases hai : (a : ℕ) = i
      · rw [ite_eq_left hai]
        by_cases hap : (a : ℕ) < p
        · rw [Finset.sum_eq_single (⟨a, hap⟩ : Fin p)]
          · simp [hai, Real.sq_sqrt (hl i)]
          · intro b _ hb
            have : ¬ (a : ℕ) = b := fun h => hb (Fin.ext h.symm)
            simp [this]
          · simp
        · have : ∀ b : Fin p, ¬ (a : ℕ) = b := fun b h => hap (h ▸ b.2)
          simp [this, hl i]
      · simp [hai]
    calc frobSq (diagT m p l - C) ≤ ∑ a : Fin m, if (a : ℕ) = i then l i else 0 :=
          Finset.sum_le_sum fun a _ => hsum a
      _ = l i := by
          rw [Finset.sum_eq_single (⟨i, i.2.trans_le hdm⟩ : Fin m)]
          · simp
          · intro a _ ha
            have : ¬ (a : ℕ) = i := fun h => ha (Fin.ext h)
            simp [this]
          · simp
  rw [← sing_sq]
  exact ((pow_le_pow_left₀ (sing_nonneg _ _) h1 2).trans (opNorm_sq_le_frobSq _)).trans h2

end JepaIsotropy

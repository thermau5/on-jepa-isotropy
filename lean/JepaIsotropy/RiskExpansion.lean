import JepaIsotropy.SpectrumRisk

/-!
# The pseudoinverse of `T Q^{1/2}` and the traces in Lemma C.3

For `T = diagT l`, `S = Q^{1/2}`, `V = emb p d` and `M₀ = Vᵀ Q V`, the pseudoinverse of `T S` is
`S V M₀⁻¹ D⁻¹ Uᵀ`.  The traces in Part 2 of Lemma C.1 become traces of `Q⁻¹` and `M₀⁻¹`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p n d : ℕ}

/-- The first `d` coordinate vectors of `ℝ^m`. -/
def emb (m d : ℕ) : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k => if (i : ℕ) = k then 1 else 0

lemma emb_orth (h : d ≤ m) : (emb m d)ᵀ * emb m d = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, i.2.trans_le h⟩ : Fin m)]
  · simp [emb, Matrix.one_apply, Fin.ext_iff]
  · intro k _ hk
    have : ¬ (k : ℕ) = i := fun h' => hk (Fin.ext h')
    simp [emb, this]
  · simp

lemma diagT_eq (l : Fin d → ℝ) :
    diagT m p l = emb m d * Matrix.diagonal (fun k => √(l k)) * (emb p d)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, diagT, emb,
    Matrix.of_apply]
  by_cases hi : (i : ℕ) < d
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · by_cases hij : (i : ℕ) = j
      · have hj : (j : ℕ) < d := hij ▸ hi
        simp [hij, hj]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have : ¬ (i : ℕ) = k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have : ∀ k : Fin d, ¬ (i : ℕ) = k := fun k h => hi (h ▸ k.2)
    simp [this, hi]

lemma block_eq (h : d ≤ p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    (emb p d)ᵀ * Q * emb p d = Q.submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
    · simp [emb]
    · intro k _ hk
      have : ¬ (k : ℕ) = i := fun h' => hk (Fin.ext h')
      simp [emb, this]
    · simp
  · intro k _ hk
    have : ¬ (k : ℕ) = j := fun h' => hk (Fin.ext h')
    simp [emb, this]
  · simp

/-! ### The deterministic part -/

/-- A symmetric invertible root `S` of `Q`, and `V` with orthonormal columns. -/
structure Root (Q S : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin d) ℝ) : Prop where
  sq : S * S = Q
  symm : Sᵀ = S
  inv : S * S⁻¹ = 1
  orth : Vᵀ * V = 1

section root

variable {Q S : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin p) (Fin d) ℝ}

lemma Root.inv' (h : Root Q S V) : S⁻¹ * S = 1 := mul_eq_one_comm.1 h.inv

lemma Root.inv_symm (h : Root Q S V) : (S⁻¹)ᵀ = S⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, h.symm]

lemma Root.inv_sq (h : Root Q S V) : S⁻¹ * S⁻¹ = Q⁻¹ := by
  rw [← h.sq, Matrix.mul_inv_rev]

lemma Root.block_det (h : Root Q S V) : IsUnit (Vᵀ * Q * V).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Vᵀ * Q * V).mulVecLin).2 fun x hx => ?_
  rw [Matrix.mulVecLin_apply] at hx
  have e : (S * V)ᵀ * (S * V) = Vᵀ * Q * V := by
    rw [Matrix.transpose_mul, h.symm, ← h.sq]; simp only [Matrix.mul_assoc]
  have h1 : ((S * V) *ᵥ x) ⬝ᵥ ((S * V) *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e, hx,
      zero_dotProduct]
  have h2 : (S * V) *ᵥ x = 0 := dotProduct_self_eq_zero.1 h1
  have h3 : (Vᵀ * S⁻¹ * (S * V)) = 1 := by
    calc Vᵀ * S⁻¹ * (S * V) = Vᵀ * (S⁻¹ * S) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.inv', Matrix.mul_one, h.orth]
  calc x = (Vᵀ * S⁻¹ * (S * V)) *ᵥ x := by rw [h3, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

lemma Root.block_inv (h : Root Q S V) : (Vᵀ * Q * V) * (Vᵀ * Q * V)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ h.block_det

lemma Root.block_inv' (h : Root Q S V) : (Vᵀ * Q * V)⁻¹ * (Vᵀ * Q * V) = 1 :=
  Matrix.nonsing_inv_mul _ h.block_det

lemma Root.block_symm (h : Root Q S V) : ((Vᵀ * Q * V)⁻¹)ᵀ = (Vᵀ * Q * V)⁻¹ := by
  have hQ : Qᵀ = Q := by rw [← h.sq, Matrix.transpose_mul, h.symm]
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]

variable {U : Matrix (Fin m) (Fin d) ℝ} {D Di : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}

/-- The pseudoinverse of `U D Vᵀ S`. -/
lemma Root.pInv (h : Root Q S V) (hU : Uᵀ * U = 1) (hD : D * Di = 1) (hDi : Diᵀ = Di)
    {κ₁ κ₂ : ℝ} (h1 : ‖Di‖ ≤ κ₁) (h2 : ‖S⁻¹‖ ≤ κ₂) :
    PInv d (U * D * Vᵀ * S) (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ) (U * Uᵀ)
      (S * V * (Vᵀ * Q * V)⁻¹ * Vᵀ * S) (κ₁ * κ₂) := by
  have hD' : Di * D = 1 := mul_eq_one_comm.1 hD
  have hb := h.block_inv
  have hb' := h.block_inv'
  have hs := h.block_symm
  have hVU : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Uᵀ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hVV : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Vᵀ * (S * (S * (V * X))) = Vᵀ * Q * V * X :=
    fun X => by rw [← h.sq]; simp only [Matrix.mul_assoc]
  set N := (Vᵀ * Q * V)⁻¹ with hN
  have hBN : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Vᵀ * Q * V * (N * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hb, Matrix.one_mul]
  have hNB : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), N * (Vᵀ * Q * V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hb', Matrix.one_mul]
  have hDD : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), D * (Di * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  have hDD' : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Di * (D * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hD', Matrix.one_mul]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc] at hVV hBN ⊢
    rw [hVV, hBN, hDD]
  · simp only [Matrix.mul_assoc, hVU, hDD']
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · simp only [Matrix.mul_assoc, hVU]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h.symm, hs, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc] at hVV hNB ⊢
    rw [hVV, hNB]
  · simp only [Matrix.mul_assoc] at hVV hBN ⊢
    rw [hVV, hBN]
  · simp only [Matrix.mul_assoc, hVU]
  · simp only [Matrix.mul_assoc] at hVV hNB ⊢
    rw [hVV, hNB]
  · simp only [Matrix.mul_assoc, hVU]
  · have e : (1 : Matrix (Fin d) (Fin d) ℝ)
        = Vᵀ * S * (S * V * N * Vᵀ * S) * (S⁻¹ * V) := by
      have e1 : S * (S⁻¹ * V) = V := by rw [← Matrix.mul_assoc, h.inv, Matrix.one_mul]
      simp only [Matrix.mul_assoc] at hVV hBN ⊢
      rw [hVV, hBN, e1, h.orth]
    calc d = (1 : Matrix (Fin d) (Fin d) ℝ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ ≤ _ := by
          rw [e]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · set A := S * V * N * Di * Uᵀ with hA
    have e : Aᵀ * A = U * Di * Vᵀ * S⁻¹ * A := by
      have e1 : S⁻¹ * (S * (V * (N * (Di * Uᵀ)))) = V * (N * (Di * Uᵀ)) := by
        rw [← Matrix.mul_assoc, h.inv', Matrix.one_mul]
      have e2 : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Vᵀ * (V * X) = X := fun X => by
        rw [← Matrix.mul_assoc, h.orth, Matrix.one_mul]
      simp only [hA, Matrix.transpose_mul, Matrix.transpose_transpose, h.symm, hs, hDi]
      simp only [Matrix.mul_assoc] at hVV hNB ⊢
      rw [e1, e2, hVV, hNB]
    have hUn : ‖U‖ ≤ 1 := by
      refine opNorm_le zero_le_one fun x => ?_
      rw [nsq_mulVec, gram, hU, Matrix.one_mulVec, nsq_eq_dot]; simp
    have hVn : ‖Vᵀ‖ ≤ 1 := by
      rw [norm_transpose]
      refine opNorm_le zero_le_one fun x => ?_
      rw [nsq_mulVec, gram, h.orth, Matrix.one_mulVec, nsq_eq_dot]; simp
    have h0 : ‖U * Di * Vᵀ * S⁻¹‖ ≤ κ₁ * κ₂ := by
      have hκ₁ := (norm_nonneg _).trans h1
      calc ‖U * Di * Vᵀ * S⁻¹‖ ≤ ‖U * Di * Vᵀ‖ * ‖S⁻¹‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ κ₁ * κ₂ := by
            refine mul_le_mul ?_ h2 (norm_nonneg _) hκ₁
            calc ‖U * Di * Vᵀ‖ ≤ ‖U * Di‖ * ‖Vᵀ‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ ‖U * Di‖ * 1 := mul_le_mul_of_nonneg_left hVn (norm_nonneg _)
              _ ≤ ‖U‖ * ‖Di‖ := by rw [mul_one]; exact Matrix.l2_opNorm_mul _ _
              _ ≤ 1 * κ₁ := mul_le_mul hUn h1 (norm_nonneg _) zero_le_one
              _ = κ₁ := one_mul _
    have h3 : ‖A‖ * ‖A‖ ≤ (κ₁ * κ₂) * ‖A‖ := by
      have h4 : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self]
      rw [← h4, e]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
    rcases (norm_nonneg A).eq_or_lt with h5 | h5
    · rw [← h5]; exact (norm_nonneg _).trans h0
    · exact le_of_mul_le_mul_right h3 h5

lemma Root.trace_inv (h : Root Q S V) : (S⁻¹ * (S⁻¹)ᵀ).trace = (Q⁻¹).trace := by
  rw [h.inv_symm, h.inv_sq]

lemma Root.trace_proj (h : Root Q S V) :
    (S⁻¹ * (S⁻¹)ᵀ * (S * V * (Vᵀ * Q * V)⁻¹ * Vᵀ * S)).trace = ((Vᵀ * Q * V)⁻¹).trace := by
  set N := (Vᵀ * Q * V)⁻¹
  have e : S⁻¹ * (S⁻¹)ᵀ * (S * V * N * Vᵀ * S) = S⁻¹ * (V * N * Vᵀ * S) := by
    rw [h.inv_symm]
    calc S⁻¹ * S⁻¹ * (S * V * N * Vᵀ * S) = S⁻¹ * (S⁻¹ * S) * (V * N * Vᵀ * S) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.inv', Matrix.mul_one]
  rw [e, Matrix.trace_mul_comm]
  have e2 : V * N * Vᵀ * S * S⁻¹ = V * (N * Vᵀ) := by
    rw [Matrix.mul_assoc _ S, h.inv, Matrix.mul_one, Matrix.mul_assoc]
  rw [e2, Matrix.trace_mul_comm, Matrix.mul_assoc, h.orth, Matrix.mul_one]

lemma Root.md_md (h : Root Q S V) (hU : Uᵀ * U = 1) (hDi : Diᵀ = Di) :
    S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ * (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ)ᵀ
      = S * (V * ((Vᵀ * Q * V)⁻¹ * (Di * Di) * (Vᵀ * Q * V)⁻¹) * Vᵀ) * S := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h.symm, h.block_symm, hDi]
  have hVU : ∀ {q : ℕ} (X : Matrix (Fin d) (Fin q) ℝ), Uᵀ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hVU]

lemma Root.trace_md (h : Root Q S V) (hU : Uᵀ * U = 1) (hDi : Diᵀ = Di) :
    (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ * (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ)ᵀ).trace
      = ((Vᵀ * Q * V)⁻¹ * (Di * Di)).trace := by
  rw [h.md_md hU hDi]
  have hb := h.block_inv
  set N := (Vᵀ * Q * V)⁻¹
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have e : Vᵀ * (Q * (V * (N * (Di * Di) * N))) = (Vᵀ * Q * V * N) * (Di * Di) * N := by
    simp only [Matrix.mul_assoc]
  rw [e, hb, Matrix.one_mul, Matrix.trace_mul_comm]

lemma Root.trace_omega_md (h : Root Q S V) (hU : Uᵀ * U = 1) (hDi : Diᵀ = Di) :
    (S⁻¹ * (S⁻¹)ᵀ
        * (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ * (S * V * (Vᵀ * Q * V)⁻¹ * Di * Uᵀ)ᵀ)).trace
      = ((Vᵀ * Q * V)⁻¹ * (Vᵀ * Q * V)⁻¹ * (Di * Di)).trace := by
  rw [h.md_md hU hDi, h.inv_symm]
  set N := (Vᵀ * Q * V)⁻¹
  have e : S⁻¹ * S⁻¹ * (S * (V * (N * (Di * Di) * N) * Vᵀ) * S)
      = S⁻¹ * ((S⁻¹ * S) * (V * (N * (Di * Di) * N) * Vᵀ) * S) := by simp only [Matrix.mul_assoc]
  rw [e, h.inv', Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc _ S, h.inv, Matrix.mul_one,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.orth, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

end root

lemma root_sqrt {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : 0 ≤ Q) (hu : IsUnit Q.det) (hdp : d ≤ p) :
    Root Q (CFC.sqrt Q) (emb p d) := by
  refine ⟨root_mul hQ, root_symm Q, Matrix.mul_nonsing_inv _ ?_, emb_orth hdp⟩
  have h : (CFC.sqrt Q).det * (CFC.sqrt Q).det = Q.det := by rw [← Matrix.det_mul, root_mul hQ]
  exact isUnit_of_mul_isUnit_left (h ▸ hu)

/-! ### The symmetry in the coordinates -/

/-- The coefficient of `1 / l i` in the second-order term, for one sample Gram matrix. -/
noncomputable def coef (d : ℕ) (b : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (i : Fin d) : ℝ :=
  let N := ((emb p d)ᵀ * Q * emb p d)⁻¹
  b * (N * N) i i + 2 * ((Q⁻¹).trace - N.trace) * N i i

/-- The sum of the coefficients over the coordinates. -/
lemma sum_coef (b : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i : Fin d, coef d b Q i
      = b * (((emb p d)ᵀ * Q * emb p d)⁻¹ * ((emb p d)ᵀ * Q * emb p d)⁻¹).trace
        + 2 * ((Q⁻¹).trace - (((emb p d)ᵀ * Q * emb p d)⁻¹).trace)
          * (((emb p d)ᵀ * Q * emb p d)⁻¹).trace := by
  simp only [coef, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]

lemma coef_perm (h : d ≤ p) (b : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (i j : Fin d) :
    coef d b (Q.submatrix (Equiv.swap (Fin.castLE h i) (Fin.castLE h j))
      (Equiv.swap (Fin.castLE h i) (Fin.castLE h j))) i = coef d b Q j := by
  set e := Equiv.swap (Fin.castLE h i) (Fin.castLE h j) with he
  set f := Equiv.swap i j with hf
  have hinj : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  have hef : ∀ k, e (Fin.castLE h k) = Fin.castLE h (f k) := fun k => by
    rw [he, hf]; exact (hinj.swap_apply i j k)
  have h1 : (Q.submatrix e e).submatrix (Fin.castLE h) (Fin.castLE h)
      = (Q.submatrix (Fin.castLE h) (Fin.castLE h)).submatrix f f := by
    ext a c
    simp only [Matrix.submatrix_apply, hef]
  simp only [coef]
  rw [block_eq h, block_eq h, h1, Matrix.inv_submatrix_equiv, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv]
  have tr : ∀ {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (g : Fin q ≃ Fin q),
      (A.submatrix g g).trace = A.trace := fun A g => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp g fun k => A k k
  rw [tr, tr]
  simp [hf]

/-- A rotation of the input keeps the law of the data. -/
lemma integral_rows_rot {R : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1)
    (f : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ) :
    ∫ z, f (fun k => rotRow R (z k)) ∂(rows n p) = ∫ z, f z ∂(rows n p) := by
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
  exact h2.integral_comp (MeasurableEquiv.measurableEmbedding _) f

/-- The average of the coefficient does not depend on the coordinate. -/
lemma integral_coef_eq (h : d ≤ p) (b : ℝ) (i j : Fin d) :
    ∫ z, coef d b (gramOf z) i ∂(rows n p) = ∫ z, coef d b (gramOf z) j ∂(rows n p) := by
  set e := Equiv.swap (Fin.castLE h i) (Fin.castLE h j) with he
  set R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a c => if a = e c then 1 else 0 with hR
  have hRR : Rᵀ * R = 1 := by
    ext a c
    rw [Matrix.mul_apply, Finset.sum_eq_single (e c)]
    · by_cases hac : a = c
      · subst hac; simp [hR]
      · have : ¬ e c = e a := fun h' => hac (e.injective h').symm
        simp [hR, hac, this]
    · intro k _ hk
      simp [hR, hk]
    · simp
  have hconj : ∀ Q : Matrix (Fin p) (Fin p) ℝ, Rᵀ * Q * R = Q.submatrix e e := by
    intro Q
    ext a c
    simp [hR, Matrix.mul_apply]
  rw [← integral_rows_rot hRR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [gramOf_rot, hconj]
  exact coef_perm h b _ i j

end JepaIsotropy

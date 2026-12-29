import JepaIsotropy.Defs

/-!
# Truncated SVD and the Eckart--Young theorem

`IsRightSVD T V` says that the columns of `V` are right singular vectors of `T` in decreasing
order.  `trunc T V r` is the rank-`r` truncation `[T]_r`.  When singular values tie, `V` is not
unique, and every result below holds for each choice.
-/

namespace JepaIsotropy

open Matrix Finset

variable {m p : ℕ}

/-- The squared Frobenius norm. -/
def frobSq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frobSq_nonneg (A : Matrix (Fin m) (Fin p) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace (A : Matrix (Fin m) (Fin p) ℝ) : frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]

lemma frobSq_transpose (A : Matrix (Fin m) (Fin p) ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobSq_neg (A : Matrix (Fin m) (Fin p) ℝ) : frobSq (-A) = frobSq A := by
  simp [frobSq]

/-- The columns of `V` are right singular vectors of `T` in decreasing order. -/
structure IsRightSVD (T : Matrix (Fin m) (Fin p) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) : Prop where
  orth : Vᵀ * V = 1
  spec : gram T = V * Matrix.diagonal (fun i : Fin p => lam T i) * Vᵀ

lemma IsRightSVD.orth' {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) : V * Vᵀ = 1 := mul_eq_one_comm.1 h.orth

/-- Every matrix has such a `V`. -/
theorem exists_isRightSVD (T : Matrix (Fin m) (Fin p) ℝ) : ∃ V, IsRightSVD T V := by
  obtain ⟨e, he⟩ := lam_eq_eigenvalues T
  set hH := gram_isHermitian T
  let b := hH.eigenvectorBasis
  let V : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => b (e j) i
  have horth : Vᵀ * V = 1 := by
    ext i j
    have h := b.orthonormal
    rw [orthonormal_iff_ite] at h
    have h2 := h (e i) (e j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
    rw [PiLp.inner_apply] at h2
    simp only [EmbeddingLike.apply_eq_iff_eq] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hmul : gram T * V = V * Matrix.diagonal (fun i : Fin p => lam T i) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hH.mulVec_eigenvectorBasis (e j)) i
    simp only [Matrix.mul_apply, V, Matrix.of_apply, he j]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  refine ⟨V, horth, ?_⟩
  rw [← hmul, Matrix.mul_assoc, mul_eq_one_comm.1 horth, Matrix.mul_one]

/-! ### Orthogonal projections -/

/-- Orthogonal projection matrices. -/
structure IsProj (P : Matrix (Fin p) (Fin p) ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

lemma IsProj.compl {P : Matrix (Fin p) (Fin p) ℝ} (h : IsProj P) : IsProj (1 - P) := by
  refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, h.symm], ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h.idem]
  simp

/-- `‖A P‖_F² = Tr(P Aᵀ A)`. -/
lemma frobSq_mul_proj (A : Matrix (Fin m) (Fin p) ℝ) {P : Matrix (Fin p) (Fin p) ℝ}
    (h : IsProj P) : frobSq (A * P) = (P * gram A).trace := by
  rw [frobSq_eq_trace, Matrix.transpose_mul, h.symm, gram,
    show P * Aᵀ * (A * P) = P * (Aᵀ * A) * P by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.idem]

/-- Pythagoras: `‖A‖_F² = ‖A P‖_F² + ‖A (1 - P)‖_F²`. -/
lemma frobSq_split (A : Matrix (Fin m) (Fin p) ℝ) {P : Matrix (Fin p) (Fin p) ℝ}
    (h : IsProj P) : frobSq A = frobSq (A * P) + frobSq (A * (1 - P)) := by
  rw [frobSq_mul_proj A h, frobSq_mul_proj A h.compl, ← Matrix.trace_add, ← Matrix.add_mul,
    add_sub_cancel, Matrix.one_mul, frobSq_eq_trace, gram]

/-- The projection onto the first `r` columns of `V`. -/
def topProj (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  V * Matrix.diagonal (fun i : Fin p => if (i : ℕ) < r then (1 : ℝ) else 0) * Vᵀ

lemma topProj_isProj {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (r : ℕ) :
    IsProj (topProj V r) := by
  constructor
  · simp [topProj, Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [topProj, show ∀ D : Matrix (Fin p) (Fin p) ℝ, V * D * Vᵀ * (V * D * Vᵀ)
      = V * (D * (Vᵀ * V) * D) * Vᵀ from fun D => by simp only [Matrix.mul_assoc], hV,
      Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp [← ite_and]

lemma card_filter_lt (r : ℕ) :
    ((Finset.univ.filter fun i : Fin p => (i : ℕ) < r).card : ℕ) = min r p := by
  have : (Finset.univ.filter fun i : Fin p => (i : ℕ) < r).map Fin.valEmbedding
      = range (min r p) := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range,
      lt_min_iff]
    exact ⟨fun ⟨a, ha, hk⟩ => hk ▸ ⟨ha, a.2⟩, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, this, card_range]

lemma trace_topProj {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (r : ℕ) :
    (topProj V r).trace = (min r p : ℕ) := by
  rw [topProj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    Matrix.trace_diagonal, Finset.sum_boole, card_filter_lt]

/-- The rank-`r` truncation `[T]_r`. -/
def trunc (T : Matrix (Fin m) (Fin p) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin p) ℝ := T * topProj V r

lemma rank_topProj_le (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : (topProj V r).rank ≤ r := by
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal]
  refine (Fintype.card_le_of_injective (fun i : {i : Fin p //
    (if (i : ℕ) < r then (1 : ℝ) else 0) ≠ 0} => (⟨i.1, ?_⟩ : Fin r)) ?_).trans
    (Fintype.card_fin r).le
  · by_contra h
    exact i.2 (ite_eq_right h)
  · intro a b hab
    exact Subtype.ext (Fin.ext (by simpa using hab))

lemma rank_trunc_le (T : Matrix (Fin m) (Fin p) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    (trunc T V r).rank ≤ r :=
  (Matrix.rank_mul_le_right _ _).trans (rank_topProj_le V r)

/-! ### Ky Fan's maximum principle -/

lemma sum_weight_le {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i) {w : Fin p → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) {r : ℕ} (hs : ∑ i, w i ≤ r) :
    ∑ i : Fin p, w i * a i ≤ ∑ i : Fin p, if (i : ℕ) < r then a i else 0 := by
  by_cases hr : r ≤ p
  · have hcard : ∑ i : Fin p, (if (i : ℕ) < r then (1 : ℝ) else 0) = r := by
      rw [Finset.sum_boole, card_filter_lt, min_eq_left hr]
    have hterm : ∀ i : Fin p, w i * a i - (if (i : ℕ) < r then a i else 0)
        ≤ (w i - if (i : ℕ) < r then (1 : ℝ) else 0) * a r := by
      intro i
      split_ifs with h
      · nlinarith [hw1 i, ha h.le]
      · nlinarith [hw0 i, ha (not_lt.1 h)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hcard] at this
    nlinarith [h0 r]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [ite_eq_left (by omega : (i : ℕ) < r)]
    nlinarith [hw1 i, h0 i]

/-- The diagonal of `Vᵀ P V` lies in `[0,1]` and sums to `Tr P`. -/
lemma proj_weights {V P : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (hP : IsProj P) :
    (∀ i, 0 ≤ (Vᵀ * P * V) i i) ∧ (∀ i, (Vᵀ * P * V) i i ≤ 1) ∧
      ∑ i, (Vᵀ * P * V) i i = P.trace := by
  have key : ∀ Q : Matrix (Fin p) (Fin p) ℝ, IsProj Q → ∀ i, 0 ≤ (Vᵀ * Q * V) i i := by
    intro Q hQ i
    have : Vᵀ * Q * V = (Q * V)ᵀ * (Q * V) := by
      rw [Matrix.transpose_mul, hQ.symm, Matrix.mul_assoc Vᵀ Q (Q * V), ← Matrix.mul_assoc Q Q V,
        hQ.idem, Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  refine ⟨key P hP, fun i => ?_, ?_⟩
  · have h := key (1 - P) hP.compl i
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV] at h
    simpa using h
  · change (Vᵀ * P * V).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.one_mul]

lemma trace_mul_gram {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (P : Matrix (Fin p) (Fin p) ℝ) :
    (P * gram T).trace = ∑ i : Fin p, (Vᵀ * P * V) i i * lam T i := by
  rw [h.spec, show P * (V * Matrix.diagonal (fun i : Fin p => lam T i) * Vᵀ)
      = (P * V * Matrix.diagonal (fun i : Fin p => lam T i)) * Vᵀ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.mul_diagonal]

/-- A projection of trace at most `r` captures at most the top `r` eigenvalues. -/
lemma kyFan {T : Matrix (Fin m) (Fin p) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    {r : ℕ} (hr : P.trace ≤ r) :
    (P * gram T).trace ≤ ∑ i : Fin p, if (i : ℕ) < r then lam T i else 0 := by
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  obtain ⟨h0, h1, hs⟩ := proj_weights hV.orth hP
  rw [trace_mul_gram hV]
  exact sum_weight_le (lam_antitone T) (lam_nonneg T) h0 h1 (hs ▸ hr)

lemma trace_topProj_mul_gram {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (r : ℕ) :
    (topProj V r * gram T).trace = ∑ i : Fin p, if (i : ℕ) < r then lam T i else 0 := by
  rw [trace_mul_gram h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [topProj, show ∀ D : Matrix (Fin p) (Fin p) ℝ, Vᵀ * (V * D * Vᵀ) * V
    = (Vᵀ * V) * D * (Vᵀ * V) from fun D => by simp only [Matrix.mul_assoc], h.orth]
  simp

/-! ### Eckart--Young -/

/-- The spectral tail `∑_{j > r} σ_j(T)²`. -/
noncomputable def tail (T : Matrix (Fin m) (Fin p) ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin p, if (i : ℕ) < r then 0 else sing T i ^ 2

lemma sing_sq (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : sing T i ^ 2 = lam T i :=
  Real.sq_sqrt (lam_nonneg T i)

lemma tail_eq (T : Matrix (Fin m) (Fin p) ℝ) (r : ℕ) :
    tail T r = frobSq T - ∑ i : Fin p, if (i : ℕ) < r then lam T i else 0 := by
  have h : frobSq T = ∑ i : Fin p, lam T i := by
    rw [frobSq_eq_trace, ← gram, ← sum_lam_eq_trace, Finset.sum_range]
  rw [h, tail, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [sing_sq]

/-- The projection leaves a matrix of rank at most `r` unchanged. -/
lemma mul_topProj_of_rank_le {C : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD C V) {r : ℕ} (hr : C.rank ≤ r) : C * topProj V r = C := by
  have hz : frobSq (C * (1 - topProj V r)) = 0 := by
    have h1 := frobSq_split C (topProj_isProj h.orth r)
    have h2 := tail_eq C r
    rw [frobSq_mul_proj C (topProj_isProj h.orth r), trace_topProj_mul_gram h] at h1
    have h3 : tail C r = 0 := Finset.sum_eq_zero fun i _ => by
      split_ifs with hi
      · rfl
      · rw [sing_sq, lam_eq_zero_of_rank_le hr (not_lt.1 hi)]
    linarith
  have hzero : C * (1 - topProj V r) = 0 := by
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).1 hz i (mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (mem_univ j)
    simpa using h2
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  exact hzero.symm

/-- **Eckart--Young, lower bound.** -/
theorem eckartYoung_le {T C : Matrix (Fin m) (Fin p) ℝ} {r : ℕ} (hr : C.rank ≤ r) :
    tail T r ≤ frobSq (C - T) := by
  obtain ⟨W, hW⟩ := exists_isRightSVD C
  have hP := topProj_isProj hW.orth r
  have hC := mul_topProj_of_rank_le hW hr
  have h1 := frobSq_split (C - T) hP
  have h2 : (C - T) * (1 - topProj W r) = -(T * (1 - topProj W r)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub C, Matrix.mul_one, hC, sub_self, zero_sub]
  have h3 := frobSq_split T hP
  have h4 : (topProj W r).trace ≤ r := by
    rw [trace_topProj hW.orth]
    exact_mod_cast min_le_left r p
  have h5 := kyFan (T := T) hP h4
  rw [h2, frobSq_neg] at h1
  rw [frobSq_mul_proj T hP] at h3
  rw [tail_eq]
  linarith [frobSq_nonneg ((C - T) * topProj W r)]

/-- **Eckart--Young, attainment** by the truncated SVD. -/
theorem eckartYoung_eq {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (r : ℕ) : frobSq (trunc T V r - T) = tail T r := by
  have hP := topProj_isProj h.orth r
  have h1 := frobSq_split T hP
  have h2 : trunc T V r - T = -(T * (1 - topProj V r)) := by
    rw [trunc, Matrix.mul_sub, Matrix.mul_one, neg_sub]
  rw [h2, frobSq_neg, tail_eq]
  rw [frobSq_mul_proj T hP, trace_topProj_mul_gram h] at h1
  linarith

end JepaIsotropy

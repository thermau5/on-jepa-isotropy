import JepaIsotropy.ExpectedRisk

/-!
# Second-order expansion of the truncation error (Lemma C.1, Part 1)

Let `E = [M + H]_d`, `F = E - M` and `N = M + H - E`.  The paper bounds the derivatives of the
truncation by contour integrals.  Here the expansion follows from exact identities:
`Nᵀ E = 0` and `N Eᵀ = 0` give `P_U N = -M†ᵀ Fᵀ N` and `N P_V = -N Fᵀ M†ᵀ`, and `rank E ≤ d` gives
`P_U^⊥ F P_V^⊥ = P_U^⊥ F (I + M† F)⁻¹ M† F P_V^⊥`.
Here `M†` is the `p × m` pseudoinverse.
-/

namespace JepaIsotropy

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p q d : ℕ}

/-! ### The Frobenius norm -/

/-- The Frobenius norm. -/
noncomputable def fn (A : Matrix (Fin m) (Fin p) ℝ) : ℝ := ‖ofM A‖

lemma fn_nonneg (A : Matrix (Fin m) (Fin p) ℝ) : 0 ≤ fn A := norm_nonneg _

lemma fn_sq (A : Matrix (Fin m) (Fin p) ℝ) : fn A ^ 2 = frobSq A := norm_sq_eq _

lemma fn_add_le (A B : Matrix (Fin m) (Fin p) ℝ) : fn (A + B) ≤ fn A + fn B :=
  norm_add_le (ofM A) (ofM B)

lemma fn_sub_le (A B : Matrix (Fin m) (Fin p) ℝ) : fn (A - B) ≤ fn A + fn B :=
  norm_sub_le (ofM A) (ofM B)

lemma fn_transpose (A : Matrix (Fin m) (Fin p) ℝ) : fn Aᵀ = fn A := by
  refine (sq_eq_sq₀ (fn_nonneg _) (fn_nonneg _)).1 ?_
  rw [fn_sq, fn_sq, frobSq_transpose]

lemma opNorm_le_fn (A : Matrix (Fin m) (Fin p) ℝ) : ‖A‖ ≤ fn A :=
  (sq_le_sq₀ (norm_nonneg _) (fn_nonneg _)).1 (by rw [fn_sq]; exact opNorm_sq_le_frobSq A)

lemma fn_mul_right (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    fn (A * B) ≤ fn A * ‖B‖ := by
  refine (sq_le_sq₀ (fn_nonneg _) (mul_nonneg (fn_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, fn_sq, fn_sq]
  exact frobSq_mul_le A B

lemma fn_mul_left (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    fn (A * B) ≤ ‖A‖ * fn B := by
  rw [← fn_transpose, Matrix.transpose_mul, ← fn_transpose B, ← norm_transpose A, mul_comm]
  exact fn_mul_right _ _

/-- `‖A B C‖_F ≤ a b c` when `‖A‖_F ≤ a`, `‖B‖ ≤ b` and `‖C‖_F ≤ c`. -/
lemma fn_mul_mul {n l : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
    {C : Matrix (Fin l) (Fin p) ℝ} {a b c : ℝ} (hA : fn A ≤ a) (hB : ‖B‖ ≤ b) (hC : fn C ≤ c) :
    fn (A * B * C) ≤ a * b * c := by
  have ha := (fn_nonneg A).trans hA
  have hb := (norm_nonneg B).trans hB
  calc fn (A * B * C) ≤ fn (A * B) * ‖C‖ := fn_mul_right _ _
    _ ≤ (fn A * ‖B‖) * fn C :=
        mul_le_mul (fn_mul_right _ _) (opNorm_le_fn _) (norm_nonneg _)
          (mul_nonneg (fn_nonneg _) (norm_nonneg _))
    _ ≤ a * b * c := mul_le_mul (mul_le_mul hA hB (norm_nonneg _) ha) hC (fn_nonneg _)
        (mul_nonneg ha hb)

/-- `‖A B C‖_F ≤ a b c` when `‖A‖ ≤ a`, `‖B‖_F ≤ b` and `‖C‖_F ≤ c`. -/
lemma fn_mul_mul' {n l : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
    {C : Matrix (Fin l) (Fin p) ℝ} {a b c : ℝ} (hA : ‖A‖ ≤ a) (hB : fn B ≤ b) (hC : fn C ≤ c) :
    fn (A * B * C) ≤ a * b * c := by
  have ha := (norm_nonneg A).trans hA
  have hb := (fn_nonneg B).trans hB
  calc fn (A * B * C) ≤ fn (A * B) * ‖C‖ := fn_mul_right _ _
    _ ≤ (‖A‖ * fn B) * fn C :=
        mul_le_mul (fn_mul_left _ _) (opNorm_le_fn _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (fn_nonneg _))
    _ ≤ a * b * c := mul_le_mul (mul_le_mul hA hB (fn_nonneg _) ha) hC (fn_nonneg _)
        (mul_nonneg ha hb)

lemma fn_sandwich {P : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    (hR : IsProj R) (A : Matrix (Fin m) (Fin p) ℝ) : fn (P * A * R) ≤ fn A := by
  calc fn (P * A * R) ≤ fn (P * A) * ‖R‖ := fn_mul_right _ _
    _ ≤ fn (P * A) * 1 := mul_le_mul_of_nonneg_left hR.norm_le_one (fn_nonneg _)
    _ ≤ ‖P‖ * fn A := by rw [mul_one]; exact fn_mul_left _ _
    _ ≤ 1 * fn A := mul_le_mul_of_nonneg_right hP.norm_le_one (fn_nonneg _)
    _ = fn A := one_mul _

/-! ### Best approximations and the transpose -/

lemma IsBest.transpose {r : ℕ} {X E : Matrix (Fin m) (Fin p) ℝ}
    (h : IsBest (lowRank r) (ofM X) (ofM E)) : IsBest (lowRank r) (ofM Xᵀ) (ofM Eᵀ) := by
  refine ⟨ofM_mem (by rw [Matrix.rank_transpose]; exact h.1), fun z hz => ?_⟩
  have hz' : ofM (toM z)ᵀ ∈ lowRank r := ofM_mem (by rw [Matrix.rank_transpose]; exact hz)
  have h1 := h.2 _ hz'
  have e1 : ‖ofM Xᵀ - ofM Eᵀ‖ = ‖ofM X - ofM E‖ := fn_transpose (X - E)
  have e2 : ‖ofM Xᵀ - z‖ = ‖ofM X - ofM (toM z)ᵀ‖ := by
    have := fn_transpose (X - (toM z)ᵀ)
    rw [Matrix.transpose_sub, Matrix.transpose_transpose] at this
    exact this
  rw [e1, e2]
  exact h1

lemma IsBest.left_orth {r : ℕ} {X E : Matrix (Fin m) (Fin p) ℝ}
    (h : IsBest (lowRank r) (ofM X) (ofM E)) : Eᵀ * (X - E) = 0 := by
  obtain ⟨P, hP, hy⟩ := h.exists_proj
  have hE : E = P * X := by
    have := congrArg toM hy
    rwa [toM_ofM, toM_lmul, toM_ofM] at this
  rw [hE, Matrix.transpose_mul, hP.symm, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc P P, hP.idem, sub_self]

lemma IsBest.right_orth {r : ℕ} {X E : Matrix (Fin m) (Fin p) ℝ}
    (h : IsBest (lowRank r) (ofM X) (ofM E)) : (X - E) * Eᵀ = 0 := by
  have h1 := congrArg Matrix.transpose h.transpose.left_orth
  simpa [Matrix.transpose_mul, Matrix.transpose_sub] using h1

/-! ### The matrix `M`, its pseudoinverse and its projections -/

/-- `Md` is the pseudoinverse of the rank-`d` matrix `M`, with `Pu` and `Pv` the projections onto
its column space and row space and `‖Md‖ ≤ κ`. -/
structure PInv (d : ℕ) (M : Matrix (Fin m) (Fin p) ℝ) (Md : Matrix (Fin p) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ) (κ : ℝ) : Prop where
  hu : M * Md = Pu
  hv : Md * M = Pv
  pu : IsProj Pu
  pv : IsProj Pv
  mr : M * Pv = M
  ml : Pu * M = M
  dl : Pv * Md = Md
  dr : Md * Pu = Md
  rk : d ≤ Pv.rank
  bd : ‖Md‖ ≤ κ

/-- The pseudoinverse from the singular value decomposition, with `κ = 1 / σ_d(M)`. -/
lemma exists_pInv (hd : 0 < d) {M : Matrix (Fin m) (Fin p) ℝ} (hM : M.rank = d) :
    0 < sing M (d - 1) ∧ ∃ Md Pu Pv, PInv d M Md Pu Pv (sing M (d - 1))⁻¹ := by
  obtain ⟨V, hV⟩ := exists_isRightSVD M
  have hpos : ∀ i < d, 0 < lam M i := fun i hi => lam_pos_of_lt_rank (by omega)
  have hs : 0 < sing M (d - 1) := Real.sqrt_pos.2 (hpos _ (by omega))
  have hvv := pinv_mul hV hpos
  have hM' : M * topProj V d = M := mul_topProj_of_rank_le hV hM.le
  have hml : M * pinv M V d * M = M := by rw [left_mul hV hpos, trunc, hM']
  have hdl := topProj_mul_pinv (r := d) hV
  refine ⟨hs, pinv M V d, M * pinv M V d, topProj V d, rfl, hvv, left_isProj hV hpos,
    topProj_isProj hV.orth d, hM', hml, hdl, ?_, ?_, norm_pinv_le hV hd hs⟩
  · rw [← Matrix.mul_assoc, hvv, hdl]
  · calc d = M.rank := hM.symm
      _ = (M * topProj V d).rank := by rw [hM']
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-! ### The three terms -/

/-- The tangent projection `P_M(H)`. -/
def tang (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Pu * H + H * Pv - Pu * H * Pv

/-- The normal block `P_U^⊥ H P_V^⊥`. -/
def normal (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  (1 - Pu) * H * (1 - Pv)

/-- The quadratic term `Q_M(H)`. -/
def quad (Md : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (Pv : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Mdᵀ * Hᵀ * normal Pu Pv H + normal Pu Pv H * Hᵀ * Mdᵀ + (1 - Pu) * (H * Md * H) * (1 - Pv)

lemma tang_eq (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin p) ℝ) : tang Pu Pv H = H - normal Pu Pv H := by
  simp only [tang, normal, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

section identities

variable {M E H : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}

lemma PInv.md_perp (h : PInv d M Md Pu Pv κ) : Md * (1 - Pu) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, h.dr, sub_self]

lemma PInv.perp_md (h : PInv d M Md Pu Pv κ) : (1 - Pv) * Md = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.dl, sub_self]

lemma PInv.md_normal (h : PInv d M Md Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    Md * normal Pu Pv H = 0 := by
  rw [normal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.md_perp, Matrix.zero_mul, Matrix.zero_mul]

lemma PInv.normal_md (h : PInv d M Md Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    normal Pu Pv H * Md = 0 := by
  rw [normal, Matrix.mul_assoc, h.perp_md, Matrix.mul_zero]

/-- `P_U N = -M†ᵀ Fᵀ N`. -/
lemma PInv.left_disc (h : PInv d M Md Pu Pv κ) {N : Matrix (Fin m) (Fin p) ℝ}
    (hN : Eᵀ * N = 0) : Pu * N = -(Mdᵀ * (E - M)ᵀ * N) := by
  have h1 : Pu = Mdᵀ * Mᵀ := by rw [← Matrix.transpose_mul, h.hu, h.pu.symm]
  rw [h1, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mdᵀ Eᵀ, hN,
    Matrix.mul_zero, zero_sub, neg_neg]

/-- `N P_V = -N Fᵀ M†ᵀ`. -/
lemma PInv.right_disc (h : PInv d M Md Pu Pv κ) {N : Matrix (Fin m) (Fin p) ℝ}
    (hN : N * Eᵀ = 0) : N * Pv = -(N * (E - M)ᵀ * Mdᵀ) := by
  have h1 : Pv = Mᵀ * Mdᵀ := by rw [← Matrix.transpose_mul, h.hv, h.pv.symm]
  rw [h1, Matrix.transpose_sub, Matrix.mul_sub, hN, zero_sub, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

/-- The rank constraint: `E = E (I + M† F)⁻¹ M† E`. -/
lemma PInv.rank_identity (h : PInv d M Md Pu Pv κ) (hE : E.rank ≤ d)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : (1 + Md * (E - M)) * B = 1) :
    E * (B * (Md * E)) = E := by
  have hB' : B * (1 + Md * (E - M)) = 1 := mul_eq_one_comm.1 hB
  have e1 : Pv * (1 + Md * (E - M)) = Md * E := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h.dl, Matrix.mul_sub, h.hv]
    abel
  have hker : LinearMap.ker E.mulVecLin = LinearMap.ker (Md * E).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    · have h1 := rank_add_ker E
      have h2 := rank_add_ker (Md * E)
      have h3 : d ≤ (Md * E).rank := by
        have h4 : Pv = (Md * E) * B := by rw [← e1, Matrix.mul_assoc, hB, Matrix.mul_one]
        calc d ≤ Pv.rank := h.rk
          _ = ((Md * E) * B).rank := by rw [← h4]
          _ ≤ _ := Matrix.rank_mul_le_left _ _
      omega
  have e2 : (Md * E) * (1 - B * (Md * E)) = 0 := by
    have e3 : (Md * E) * B * (Md * E) = Md * E := by
      rw [← e1, Matrix.mul_assoc Pv, hB, Matrix.mul_one, ← Matrix.mul_assoc, h.pv.idem]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e3, sub_self]
  have e4 : E * (1 - B * (Md * E)) = 0 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    have hx : (1 - B * (Md * E)) *ᵥ Pi.single j 1 ∈ LinearMap.ker (Md * E).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e2, Matrix.zero_mulVec]
    rw [← hker] at hx
    exact hx
  rw [Matrix.mul_sub, Matrix.mul_one] at e4
  exact (sub_eq_zero.1 e4).symm

/-- `P_U^⊥ F P_V^⊥ = P_U^⊥ F B M† F P_V^⊥` with `B = (I + M† F)⁻¹`. -/
lemma PInv.normal_block (h : PInv d M Md Pu Pv κ) (hE : E.rank ≤ d)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : (1 + Md * (E - M)) * B = 1) :
    normal Pu Pv (E - M) = (1 - Pu) * ((E - M) * B * (Md * (E - M))) * (1 - Pv) := by
  have h1 : (1 - Pu) * M = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, h.ml, sub_self]
  have h2 : M * (1 - Pv) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.mr, sub_self]
  have h3 : (1 - Pu) * (E - M) = (1 - Pu) * E := by rw [Matrix.mul_sub, h1, sub_zero]
  have h4 : (E - M) * (1 - Pv) = E * (1 - Pv) := by rw [Matrix.sub_mul, h2, sub_zero]
  have h5 := h.rank_identity hE hB
  calc normal Pu Pv (E - M) = (1 - Pu) * E * (1 - Pv) := by rw [normal, h3]
    _ = (1 - Pu) * (E * (B * (Md * E))) * (1 - Pv) := by rw [h5]
    _ = ((1 - Pu) * E) * B * (Md * (E * (1 - Pv))) := by simp only [Matrix.mul_assoc]
    _ = ((1 - Pu) * (E - M)) * B * (Md * ((E - M) * (1 - Pv))) := by rw [h3, h4]
    _ = _ := by simp only [Matrix.mul_assoc]

end identities

/-! ### Part 1 of Lemma C.1 -/

section bounds

variable {M E H : Matrix (Fin m) (Fin p) ℝ} {Md : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}

/-- `(I + A)⁻¹` for `‖A‖ ≤ 1/2`, with norm at most `2`. -/
lemma exists_inv_one_add {A : Matrix (Fin p) (Fin p) ℝ} (hA : ‖A‖ ≤ 1 / 2) :
    ∃ B, (1 + A) * B = 1 ∧ ‖B‖ ≤ 2 := by
  have h1 : ‖-A‖ < 1 := by rw [norm_neg]; linarith
  have hu := (Units.oneSub (-A) h1).isUnit
  rw [Units.val_oneSub, sub_neg_eq_add] at hu
  refine ⟨(1 + A)⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), ?_⟩
  have h2 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  set B := (1 + A)⁻¹
  have h3 : B = 1 - A * B := by
    rw [Matrix.add_mul, Matrix.one_mul] at h2
    exact eq_sub_of_add_eq h2
  have h4 : ‖B‖ ≤ 1 + 1 / 2 * ‖B‖ := by
    calc ‖B‖ = ‖1 - A * B‖ := by rw [← h3]
      _ ≤ ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + ‖A * B‖ := norm_sub_le _ _
      _ ≤ 1 + ‖A‖ * ‖B‖ := add_le_add (norm_one_le p) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 + 1 / 2 * ‖B‖ := by
          have := mul_le_mul_of_nonneg_right hA (norm_nonneg B)
          linarith
  linarith

/-- What the proofs below use about a truncation `E` of `M + H`. -/
structure Trunc (d : ℕ) (M E H : Matrix (Fin m) (Fin p) ℝ) : Prop where
  rank : E.rank ≤ d
  left : Eᵀ * (M + H - E) = 0
  right : (M + H - E) * Eᵀ = 0
  disc : fn (M + H - E) ≤ fn H

lemma IsBest.trunc (hM : M.rank ≤ d) (h : IsBest (lowRank d) (ofM (M + H)) (ofM E)) :
    Trunc d M E H := by
  refine ⟨h.1, h.left_orth, h.right_orth, ?_⟩
  have h1 := h.2 (ofM M) (ofM_mem hM)
  have e : ofM (M + H) - ofM M = ofM H := by
    have : toM (ofM (M + H) - ofM M) = H := by rw [toM_sub, toM_ofM, toM_ofM]; abel
    exact congrArg ofM this
  rw [e] at h1
  exact h1

lemma Trunc.err (_h : Trunc d M E H) : E - M = H - (M + H - E) := by abel

lemma Trunc.err_le (h : Trunc d M E H) : fn (E - M) ≤ 2 * fn H := by
  rw [h.err]
  have := fn_sub_le H (M + H - E)
  have := h.disc
  linarith

lemma fn_normal_le (hu : IsProj Pu) (hv : IsProj Pv) (A : Matrix (Fin m) (Fin p) ℝ) :
    fn (normal Pu Pv A) ≤ fn A := fn_sandwich hu.compl hv.compl A

lemma fn_tang_le (hu : IsProj Pu) (hv : IsProj Pv) (H : Matrix (Fin m) (Fin p) ℝ) :
    fn (tang Pu Pv H) ≤ 2 * fn H := by
  rw [tang_eq]
  have := fn_sub_le H (normal Pu Pv H)
  have := fn_normal_le hu hv H
  linarith

/-- The error after the linear term: `F - P_M(H) = F₂₂ - P_U N - N P_V + P_U N P_V`. -/
lemma PInv.first_identity (h : PInv d M Md Pu Pv κ) (ht : Trunc d M E H) :
    E - M - tang Pu Pv H
      = normal Pu Pv (E - M) + Mdᵀ * (E - M)ᵀ * (M + H - E) + (M + H - E) * (E - M)ᵀ * Mdᵀ
        + Mdᵀ * (E - M)ᵀ * ((M + H - E) * (E - M)ᵀ * Mdᵀ) := by
  set N := M + H - E with hN
  have h1 : Mdᵀ * (E - M)ᵀ * N = -(Pu * N) := by rw [h.left_disc ht.left, neg_neg]
  have h2 : N * (E - M)ᵀ * Mdᵀ = -(N * Pv) := by rw [h.right_disc ht.right, neg_neg]
  have h3 : Mdᵀ * (E - M)ᵀ * (N * (E - M)ᵀ * Mdᵀ) = Pu * N * Pv := by
    rw [h2, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.neg_mul, neg_neg]
  have h4 : normal Pu Pv (E - M) = normal Pu Pv H - normal Pu Pv N := by
    rw [ht.err, ← hN]; simp only [normal, Matrix.mul_sub, Matrix.sub_mul]; abel
  have h5 : normal Pu Pv N = N - Pu * N - N * Pv + Pu * N * Pv := by
    simp only [normal, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [h3, h1, h2, h4, h5, tang_eq]
  have := ht.err
  rw [← hN] at this
  rw [this]
  abel

/-- The bound after the linear term. -/
theorem PInv.first_order (h : PInv d M Md Pu Pv κ) (ht : Trunc d M E H) :
    fn (E - M - tang Pu Pv H) ≤ 14 * κ * fn H ^ 2 := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h.bd
  have hη := fn_nonneg H
  have hF := ht.err_le
  have hN := ht.disc
  have hMt : ‖Mdᵀ‖ ≤ κ := by rw [norm_transpose]; exact h.bd
  have hFt : fn (E - M)ᵀ ≤ 2 * fn H := by rw [fn_transpose]; exact hF
  by_cases hs : κ * fn H ≤ 1 / 4
  · have hA : ‖Md * (E - M)‖ ≤ 1 / 2 := by
      calc ‖Md * (E - M)‖ ≤ ‖Md‖ * ‖E - M‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ κ * (2 * fn H) := mul_le_mul h.bd ((opNorm_le_fn _).trans hF) (norm_nonneg _) hκ
        _ ≤ 1 / 2 := by linarith
    obtain ⟨B, hB, hB2⟩ := exists_inv_one_add hA
    have t1 : fn (normal Pu Pv (E - M)) ≤ 8 * κ * fn H ^ 2 := by
      rw [h.normal_block ht.rank hB]
      refine (fn_sandwich h.pu.compl h.pv.compl _).trans ?_
      have h1 : fn (Md * (E - M)) ≤ κ * (2 * fn H) :=
        (fn_mul_left _ _).trans (mul_le_mul h.bd hF (fn_nonneg _) hκ)
      refine (fn_mul_mul hF hB2 h1).trans (le_of_eq ?_)
      ring
    have t2 : fn (Mdᵀ * (E - M)ᵀ * (M + H - E)) ≤ 2 * κ * fn H ^ 2 :=
      (fn_mul_mul' hMt hFt hN).trans (le_of_eq (by ring))
    have t3 : fn ((M + H - E) * (E - M)ᵀ * Mdᵀ) ≤ 2 * κ * fn H ^ 2 := by
      calc fn ((M + H - E) * (E - M)ᵀ * Mdᵀ)
          ≤ fn ((M + H - E) * (E - M)ᵀ) * ‖Mdᵀ‖ := fn_mul_right _ _
        _ ≤ (fn H * (2 * fn H)) * κ := by
            refine mul_le_mul ((fn_mul_right _ _).trans ?_) hMt (norm_nonneg _) (by positivity)
            exact mul_le_mul hN ((opNorm_le_fn _).trans hFt) (norm_nonneg _) hη
        _ = _ := by ring
    have t4 : fn (Mdᵀ * (E - M)ᵀ * ((M + H - E) * (E - M)ᵀ * Mdᵀ)) ≤ 2 * κ * fn H ^ 2 := by
      refine (fn_mul_mul' hMt hFt t3).trans ?_
      have : κ * (2 * fn H) * (2 * κ * fn H ^ 2) = (4 * (κ * fn H)) * (κ * fn H ^ 2) := by ring
      rw [this]
      have h2 : 0 ≤ κ * fn H ^ 2 := by positivity
      nlinarith
    rw [h.first_identity ht]
    refine (fn_add_le _ _).trans ?_
    have := fn_add_le (normal Pu Pv (E - M) + Mdᵀ * (E - M)ᵀ * (M + H - E))
      ((M + H - E) * (E - M)ᵀ * Mdᵀ)
    have := fn_add_le (normal Pu Pv (E - M)) (Mdᵀ * (E - M)ᵀ * (M + H - E))
    linarith
  · push Not at hs
    have e : E - M - tang Pu Pv H = normal Pu Pv H - (M + H - E) := by rw [tang_eq]; abel
    rw [e]
    have h1 := fn_sub_le (normal Pu Pv H) (M + H - E)
    have h2 := fn_normal_le h.pu h.pv H
    nlinarith

lemma PInv.fn_quad_le (h : PInv d M Md Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    fn (quad Md Pu Pv H) ≤ 3 * κ * fn H ^ 2 := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h.bd
  have hη := fn_nonneg H
  have hMt : ‖Mdᵀ‖ ≤ κ := by rw [norm_transpose]; exact h.bd
  have hHt : fn Hᵀ ≤ fn H := (fn_transpose H).le
  have hD := fn_normal_le h.pu h.pv H
  have t1 : fn (Mdᵀ * Hᵀ * normal Pu Pv H) ≤ κ * fn H * fn H := fn_mul_mul' hMt hHt hD
  have t2 : fn (normal Pu Pv H * Hᵀ * Mdᵀ) ≤ κ * fn H * fn H := by
    have e : normal Pu Pv H * Hᵀ * Mdᵀ = (Md * H * (normal Pu Pv H)ᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, fn_transpose]
    exact fn_mul_mul' h.bd le_rfl (by rw [fn_transpose]; exact hD)
  have t3 : fn ((1 - Pu) * (H * Md * H) * (1 - Pv)) ≤ fn H * κ * fn H :=
    (fn_sandwich h.pu.compl h.pv.compl _).trans (fn_mul_mul le_rfl h.bd le_rfl)
  rw [quad]
  have := fn_add_le (Mdᵀ * Hᵀ * normal Pu Pv H + normal Pu Pv H * Hᵀ * Mdᵀ)
    ((1 - Pu) * (H * Md * H) * (1 - Pv))
  have := fn_add_le (Mdᵀ * Hᵀ * normal Pu Pv H) (normal Pu Pv H * Hᵀ * Mdᵀ)
  linarith

/-- The error after the quadratic term, for a small perturbation. -/
lemma PInv.second_identity (h : PInv d M Md Pu Pv κ) (ht : Trunc d M E H)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : (1 + Md * (E - M)) * B = 1) :
    E - M - tang Pu Pv H - quad Md Pu Pv H
      = (1 - Pu) * ((E - M - tang Pu Pv H) * Md * (E - M)
            + tang Pu Pv H * Md * (E - M - tang Pu Pv H)
            - (E - M) * (Md * (E - M) * B) * (Md * (E - M))) * (1 - Pv)
        + (Mdᵀ * (E - M - tang Pu Pv H)ᵀ * (M + H - E)
            - Mdᵀ * (tang Pu Pv H)ᵀ * (E - M - tang Pu Pv H))
        + ((M + H - E) * (E - M - tang Pu Pv H)ᵀ * Mdᵀ
            - (E - M - tang Pu Pv H) * (tang Pu Pv H)ᵀ * Mdᵀ)
        + Mdᵀ * (E - M)ᵀ * ((M + H - E) * (E - M)ᵀ * Mdᵀ) := by
  have hB1 : B = 1 - Md * (E - M) * B := by
    rw [Matrix.add_mul, Matrix.one_mul] at hB
    exact eq_sub_of_add_eq hB
  have a1 : Md * H = Md * tang Pu Pv H := by
    rw [tang_eq, Matrix.mul_sub, h.md_normal, sub_zero]
  have a2 : H * Md = tang Pu Pv H * Md := by
    rw [tang_eq, Matrix.sub_mul, h.normal_md, sub_zero]
  have a3 : Mdᵀ * Hᵀ = Mdᵀ * (tang Pu Pv H)ᵀ := by
    rw [← Matrix.transpose_mul, a2, Matrix.transpose_mul]
  have a4 : Hᵀ * Mdᵀ = (tang Pu Pv H)ᵀ * Mdᵀ := by
    rw [← Matrix.transpose_mul, a1, Matrix.transpose_mul]
  have a5 : normal Pu Pv H = (M + H - E) + (E - M - tang Pu Pv H) := by rw [tang_eq]; abel
  have b1 : Mdᵀ * Hᵀ * normal Pu Pv H = Mdᵀ * (tang Pu Pv H)ᵀ * (M + H - E)
      + Mdᵀ * (tang Pu Pv H)ᵀ * (E - M - tang Pu Pv H) := by rw [a3, a5, Matrix.mul_add]
  have b2 : normal Pu Pv H * Hᵀ * Mdᵀ = (M + H - E) * (tang Pu Pv H)ᵀ * Mdᵀ
      + (E - M - tang Pu Pv H) * (tang Pu Pv H)ᵀ * Mdᵀ := by
    rw [Matrix.mul_assoc, a4, a5, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have b3 : H * Md * H = tang Pu Pv H * Md * tang Pu Pv H := by
    rw [a2, Matrix.mul_assoc, a1, Matrix.mul_assoc]
  have b4 : normal Pu Pv (E - M) = (1 - Pu) * ((E - M) * Md * (E - M)
      - (E - M) * (Md * (E - M) * B) * (Md * (E - M))) * (1 - Pv) := by
    rw [h.normal_block ht.rank hB]
    congr 2
    nth_rewrite 1 [hB1]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc (E - M) Md]
  have c1 := h.first_identity ht
  rw [quad, b1, b2, b3]
  generalize hF : E - M = F at *
  generalize hP : tang Pu Pv H = P at *
  generalize hN : M + H - E = N at *
  refine (congrArg (· - (Mdᵀ * Pᵀ * N + Mdᵀ * Pᵀ * (F - P) + (N * Pᵀ * Mdᵀ + (F - P) * Pᵀ * Mdᵀ)
    + (1 - Pu) * (P * Md * P) * (1 - Pv))) c1).trans ?_
  simp only [b4]
  have d3 : F * Md * F - F * (Md * F * B) * (Md * F)
      = P * Md * P + ((F - P) * Md * F + P * Md * (F - P) - F * (Md * F * B) * (Md * F)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [d3, Matrix.mul_add (1 - Pu), Matrix.add_mul _ _ (1 - Pv)]
  generalize (1 - Pu) * (P * Md * P) * (1 - Pv) = Z1
  generalize (1 - Pu) * ((F - P) * Md * F + P * Md * (F - P) - F * (Md * F * B) * (Md * F))
    * (1 - Pv) = Z2
  generalize Mdᵀ * Fᵀ * (N * Fᵀ * Mdᵀ) = Z3
  simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- The bound after the quadratic term. -/
theorem PInv.second_order (h : PInv d M Md Pu Pv κ) (ht : Trunc d M E H) :
    fn (E - M - tang Pu Pv H - quad Md Pu Pv H) ≤ 160 * κ ^ 2 * fn H ^ 3 := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h.bd
  have hη := fn_nonneg H
  have hF := ht.err_le
  have hN := ht.disc
  have hR := h.first_order ht
  have hP := fn_tang_le h.pu h.pv H
  have hMt : ‖Mdᵀ‖ ≤ κ := by rw [norm_transpose]; exact h.bd
  by_cases hs : κ * fn H ≤ 1 / 4
  · have hA : ‖Md * (E - M)‖ ≤ 1 / 2 := by
      calc ‖Md * (E - M)‖ ≤ ‖Md‖ * ‖E - M‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ κ * (2 * fn H) := mul_le_mul h.bd ((opNorm_le_fn _).trans hF) (norm_nonneg _) hκ
        _ ≤ 1 / 2 := by linarith
    obtain ⟨B, hB, hB2⟩ := exists_inv_one_add hA
    rw [h.second_identity ht hB]
    generalize E - M - tang Pu Pv H = R at *
    generalize E - M = F at *
    generalize tang Pu Pv H = P at *
    generalize M + H - E = N at *
    have hFt : fn Fᵀ ≤ 2 * fn H := by rwa [fn_transpose]
    have hPt : fn Pᵀ ≤ 2 * fn H := by rwa [fn_transpose]
    have hRt : fn Rᵀ ≤ 14 * κ * fn H ^ 2 := by rwa [fn_transpose]
    have hNt : fn Nᵀ ≤ fn H := by rwa [fn_transpose]
    have hMF : fn (Md * F) ≤ κ * (2 * fn H) :=
      (fn_mul_left _ _).trans (mul_le_mul h.bd hF (fn_nonneg _) hκ)
    have flip3 : ∀ X Y : Matrix (Fin m) (Fin p) ℝ, fn (X * Yᵀ * Mdᵀ) = fn (Md * Y * Xᵀ) := by
      intro X Y
      rw [← fn_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have t1 : fn (R * Md * F) ≤ 28 * κ ^ 2 * fn H ^ 3 :=
      (fn_mul_mul hR h.bd hF).trans (le_of_eq (by ring))
    have t2 : fn (P * Md * R) ≤ 28 * κ ^ 2 * fn H ^ 3 :=
      (fn_mul_mul hP h.bd hR).trans (le_of_eq (by ring))
    have t3 : fn (F * (Md * F * B) * (Md * F)) ≤ 16 * κ ^ 2 * fn H ^ 3 := by
      have h1 : ‖Md * F * B‖ ≤ κ * (2 * fn H) * 2 :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul ((opNorm_le_fn _).trans hMF) hB2 (norm_nonneg _) (by positivity))
      exact (fn_mul_mul hF h1 hMF).trans (le_of_eq (by ring))
    have t4 : fn (Mdᵀ * Rᵀ * N) ≤ 14 * κ ^ 2 * fn H ^ 3 :=
      (fn_mul_mul' hMt hRt hN).trans (le_of_eq (by ring))
    have t5 : fn (Mdᵀ * Pᵀ * R) ≤ 28 * κ ^ 2 * fn H ^ 3 :=
      (fn_mul_mul' hMt hPt hR).trans (le_of_eq (by ring))
    have t6 : fn (N * Rᵀ * Mdᵀ) ≤ 14 * κ ^ 2 * fn H ^ 3 := by
      rw [flip3]; exact (fn_mul_mul' h.bd hR hNt).trans (le_of_eq (by ring))
    have t7 : fn (R * Pᵀ * Mdᵀ) ≤ 28 * κ ^ 2 * fn H ^ 3 := by
      rw [flip3]; exact (fn_mul_mul' h.bd hP hRt).trans (le_of_eq (by ring))
    have t8 : fn (Mdᵀ * Fᵀ * (N * Fᵀ * Mdᵀ)) ≤ 4 * κ ^ 2 * fn H ^ 3 := by
      have h1 : fn (N * Fᵀ * Mdᵀ) ≤ κ * (2 * fn H) * fn H := by
        rw [flip3]; exact fn_mul_mul' h.bd hF hNt
      exact (fn_mul_mul' hMt hFt h1).trans (le_of_eq (by ring))
    have s1 := fn_sandwich h.pu.compl h.pv.compl
      (R * Md * F + P * Md * R - F * (Md * F * B) * (Md * F))
    have s2 := fn_sub_le (R * Md * F + P * Md * R) (F * (Md * F * B) * (Md * F))
    have s3 := fn_add_le (R * Md * F) (P * Md * R)
    have s4 := fn_sub_le (Mdᵀ * Rᵀ * N) (Mdᵀ * Pᵀ * R)
    have s5 := fn_sub_le (N * Rᵀ * Mdᵀ) (R * Pᵀ * Mdᵀ)
    refine (fn_add_le _ _).trans ?_
    refine (add_le_add_left (fn_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (fn_add_le _ _) _) _).trans ?_
    linarith
  · push Not at hs
    have e : E - M - tang Pu Pv H - quad Md Pu Pv H
        = normal Pu Pv H - (M + H - E) - quad Md Pu Pv H := by rw [tang_eq]; abel
    rw [e]
    have h1 := fn_sub_le (normal Pu Pv H - (M + H - E)) (quad Md Pu Pv H)
    have h2 := fn_sub_le (normal Pu Pv H) (M + H - E)
    have h3 := fn_normal_le h.pu h.pv H
    have h4 := h.fn_quad_le H
    have h5 : fn H ≤ 4 * (κ * fn H) * fn H := by nlinarith
    have h6 : κ * fn H ^ 2 ≤ 4 * (κ ^ 2 * fn H ^ 3) := by
      have h7 : 0 ≤ κ * fn H ^ 2 := by positivity
      nlinarith
    have h8 : 0 ≤ κ ^ 2 * fn H ^ 3 := by positivity
    nlinarith

end bounds

/-- **Lemma C.1, Part 1.**  For `M` of rank `d`, every `H` and every truncation `E` of `M + H` at
rank `d`, with `h = σ_d(M)`,
`‖E - M - P_M(H)‖_F ≤ 14 ‖H‖_F² / h` and `‖E - M - P_M(H) - Q_M(H)‖_F ≤ 160 ‖H‖_F³ / h²`. -/
theorem truncation_expansion (hd : 0 < d) {M : Matrix (Fin m) (Fin p) ℝ} (hM : M.rank = d) :
    0 < sing M (d - 1) ∧ ∃ Md Pu Pv, PInv d M Md Pu Pv (sing M (d - 1))⁻¹ ∧
      ∀ H E : Matrix (Fin m) (Fin p) ℝ, IsBest (lowRank d) (ofM (M + H)) (ofM E) →
        fn (E - M - tang Pu Pv H) ≤ 14 * fn H ^ 2 / sing M (d - 1) ∧
        fn (E - M - tang Pu Pv H - quad Md Pu Pv H) ≤ 160 * fn H ^ 3 / sing M (d - 1) ^ 2 := by
  obtain ⟨hs, Md, Pu, Pv, h⟩ := exists_pInv hd hM
  refine ⟨hs, Md, Pu, Pv, h, fun H E hE => ?_⟩
  have ht := hE.trunc hM.le
  refine ⟨(h.first_order ht).trans (le_of_eq ?_), (h.second_order ht).trans (le_of_eq ?_)⟩
  · field_simp
  · field_simp

end JepaIsotropy

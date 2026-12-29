import JepaIsotropy.Spectral

/-!
# Operator norms, Weyl's inequality and Wedin's bound

`‖A‖` is the operator norm (Mathlib's `Matrix.Norms.L2Operator`).
-/

namespace JepaIsotropy

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {m p q : ℕ}

/-- The squared Euclidean norm. -/
def nsq {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i, x i ^ 2

lemma nsq_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_eq_dot {k : ℕ} (x : Fin k → ℝ) : nsq x = x ⬝ᵥ x := by simp [nsq, dotProduct, sq]

lemma nsq_eq_norm {k : ℕ} (x : Fin k → ℝ) : nsq x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [nsq]

lemma nsq_mulVec_le (A : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) :
    nsq (A *ᵥ x) ≤ ‖A‖ ^ 2 * nsq x := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  rw [nsq_eq_norm, nsq_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) 2

lemma opNorm_le {A : Matrix (Fin m) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, nsq (A *ᵥ x) ≤ c ^ 2 * nsq x) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h (WithLp.ofLp x)
  rw [nsq_eq_norm, nsq_eq_norm, ← mul_pow] at h1
  have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg hc (norm_nonneg _))
  have h3 : ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ c * ‖x‖ := by simpa using h2
  exact h3

lemma norm_transpose (A : Matrix (Fin m) (Fin p) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

lemma nsq_mulVec (A : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) :
    nsq (A *ᵥ x) = x ⬝ᵥ (gram A *ᵥ x) := by
  rw [nsq_eq_dot, gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

lemma nsq_orth {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (x : Fin p → ℝ) :
    nsq (V *ᵥ x) = nsq x := by
  rw [nsq_mulVec, gram, hV, Matrix.one_mulVec, nsq_eq_dot]

lemma IsProj.norm_le_one {P : Matrix (Fin p) (Fin p) ℝ} (h : IsProj P) : ‖P‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h.symm, h.idem] at h1
  by_contra hc
  nlinarith [norm_nonneg P]

/-! ### Functions of the spectrum -/

/-- `V diag(d) Vᵀ`. -/
def spec (V : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  V * Matrix.diagonal d * Vᵀ

lemma spec_mul {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (d e : Fin p → ℝ) :
    spec V d * spec V e = spec V fun i => d i * e i := by
  rw [spec, spec, spec, show V * Matrix.diagonal d * Vᵀ * (V * Matrix.diagonal e * Vᵀ)
    = V * (Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal e) * Vᵀ by
      simp only [Matrix.mul_assoc], hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

lemma spec_transpose (V : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) :
    (spec V d)ᵀ = spec V d := by
  simp [spec, Matrix.transpose_mul, Matrix.mul_assoc]

lemma spec_one {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) : spec V (fun _ => 1) = 1 := by
  rw [spec, Matrix.diagonal_one, Matrix.mul_one, mul_eq_one_comm.1 hV]

lemma one_sub_topProj {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (r : ℕ) :
    1 - topProj V r = spec V fun i => if (i : ℕ) < r then 0 else 1 := by
  rw [← spec_one hV, topProj, spec, spec, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]
  congr 3
  funext i
  split_ifs <;> simp

lemma nsq_mul_spec {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (d : Fin p → ℝ) (x : Fin p → ℝ) :
    nsq ((T * spec V d) *ᵥ x) = ∑ i : Fin p, lam T i * d i ^ 2 * (Vᵀ *ᵥ x) i ^ 2 := by
  have hg : gram (T * spec V d) = spec V fun i => d i * (lam T i * d i) := by
    rw [gram, Matrix.transpose_mul, spec_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ,
      ← gram, h.spec, ← spec_mul h.orth, ← spec_mul h.orth]
    rfl
  rw [nsq_mulVec, hg, spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

lemma norm_mul_spec_le {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) {d : Fin p → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i : Fin p, lam T i * d i ^ 2 ≤ c ^ 2) : ‖T * spec V d‖ ≤ c := by
  refine opNorm_le hc fun x => ?_
  have hVt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose, h.orth']
  rw [nsq_mul_spec h, ← nsq_orth hVt x, nsq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

lemma sing_nonneg (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : 0 ≤ sing T i := Real.sqrt_nonneg _

lemma sing_antitone (T : Matrix (Fin m) (Fin p) ℝ) : Antitone (sing T) := fun _ _ h =>
  Real.sqrt_le_sqrt (lam_antitone T h)

/-- `‖T (1 - P_r)‖ ≤ σ_{r+1}(T)`. -/
lemma norm_mul_compl_le {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (r : ℕ) : ‖T * (1 - topProj V r)‖ ≤ sing T r := by
  rw [one_sub_topProj h.orth]
  refine norm_mul_spec_le h (sing_nonneg T r) fun i => ?_
  rw [sing_sq]
  split_ifs with hi
  · simpa using lam_nonneg T r
  · simpa using lam_antitone T (not_lt.1 hi)

lemma norm_le_sing_zero (T : Matrix (Fin m) (Fin p) ℝ) : ‖T‖ ≤ sing T 0 := by
  obtain ⟨V, h⟩ := exists_isRightSVD T
  have h1 := norm_mul_spec_le h (d := fun _ => 1) (sing_nonneg T 0) fun i => by
    rw [sing_sq]
    simpa using lam_antitone T (Nat.zero_le (i : ℕ))
  rwa [spec_one h.orth, Matrix.mul_one] at h1

/-- **Best rank-`r` approximation in operator norm, lower bound.** -/
theorem sing_le_norm_sub {T C : Matrix (Fin m) (Fin p) ℝ} {r : ℕ} (hr : C.rank ≤ r) :
    sing T r ≤ ‖T - C‖ := by
  by_cases hrp : r < p
  swap
  · rw [sing, lam, dite_eq_right hrp, Real.sqrt_zero]
    exact norm_nonneg _
  obtain ⟨V, h⟩ := exists_isRightSVD T
  -- a nonzero vector in the span of the first `r + 1` singular vectors that `C` kills
  let J : Matrix (Fin p) (Fin (r + 1)) ℝ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0
  have hker : ∃ c : Fin (r + 1) → ℝ, c ≠ 0 ∧ (C * V * J) *ᵥ c = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (C * V * J).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      by_contra hne
      exact hno c hne hc
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 : (C * V * J).rank ≤ r :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hr)
    rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply', h1] at h2
    simp at h2
  obtain ⟨c, hc0, hc⟩ := hker
  set y := J *ᵥ c with hy
  have hy1 : ∀ i : Fin p, ¬ (i : ℕ) < r + 1 → y i = 0 := by
    intro i hi
    rw [hy, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (i : ℕ) ≠ j := by omega
    simp [J, this]
  have hy2 : ∀ j : Fin (r + 1), y ⟨j, by omega⟩ = c j := by
    intro j
    rw [hy, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [J]
    · intro b _ hb
      have : (j : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
      simp [J, this]
    · simp
  have hypos : 0 < nsq y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    refine lt_of_lt_of_le (sq_pos_of_ne_zero (a := y ⟨j, by omega⟩) (by rw [hy2]; exact hj)) ?_
    exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ _)
  set x := V *ᵥ y with hx
  have hxn : nsq x = nsq y := nsq_orth h.orth y
  have hCx : C *ᵥ x = 0 := by
    rw [hx, hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  have hVx : Vᵀ *ᵥ x = y := by rw [hx, Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec]
  have hTx : lam T r * nsq y ≤ nsq (T *ᵥ x) := by
    have h1 := nsq_mul_spec h (fun _ => 1) x
    rw [spec_one h.orth, Matrix.mul_one, hVx] at h1
    rw [h1, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < r + 1
    · have := lam_antitone T (Nat.lt_succ_iff.1 hi)
      simpa using mul_le_mul_of_nonneg_right this (sq_nonneg (y i))
    · simp [hy1 i hi]
  have hsub : (T - C) *ᵥ x = T *ᵥ x := by rw [Matrix.sub_mulVec, hCx, sub_zero]
  have h2 := nsq_mulVec_le (T - C) x
  rw [hsub, hxn] at h2
  have h3 : lam T r ≤ ‖T - C‖ ^ 2 := le_of_mul_le_mul_right (hTx.trans h2) hypos
  rw [sing]
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h3⟩

lemma norm_eq_sing_zero (T : Matrix (Fin m) (Fin p) ℝ) : ‖T‖ = sing T 0 := by
  refine le_antisymm (norm_le_sing_zero T) ?_
  have h := sing_le_norm_sub (T := T) (C := 0) (r := 0) (by simp)
  simpa using h

/-- **Weyl's inequality** for singular values. -/
theorem weyl (A B : Matrix (Fin m) (Fin p) ℝ) (r : ℕ) : sing A r ≤ sing B r + ‖A - B‖ := by
  obtain ⟨V, h⟩ := exists_isRightSVD B
  have h1 := sing_le_norm_sub (T := A) (rank_trunc_le B V r)
  have h2 : A - trunc B V r = (A - B) + B * (1 - topProj V r) := by
    rw [trunc, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [h2] at h1
  linarith [norm_add_le (A - B) (B * (1 - topProj V r)), norm_mul_compl_le h r]

/-! ### The truncated pseudoinverse and the left projection -/

/-- The pseudoinverse of `[T]_r`. -/
noncomputable def pinv (T : Matrix (Fin m) (Fin p) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    Matrix (Fin p) (Fin m) ℝ :=
  spec V (fun i => if (i : ℕ) < r then (lam T i)⁻¹ else 0) * Tᵀ

section Pinv

variable {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {r : ℕ}

lemma pinv_mul (h : IsRightSVD T V) (hpos : ∀ i < r, 0 < lam T i) :
    pinv T V r * T = topProj V r := by
  rw [pinv, Matrix.mul_assoc, ← gram, h.spec, ← spec, spec_mul h.orth, topProj, spec]
  congr 3
  funext i
  split_ifs with hi
  · exact inv_mul_cancel₀ (hpos i hi).ne'
  · simp

lemma topProj_mul_pinv (h : IsRightSVD T V) : topProj V r * pinv T V r = pinv T V r := by
  rw [pinv, ← Matrix.mul_assoc, topProj, ← spec, spec_mul h.orth]
  congr 2
  funext i
  split_ifs <;> simp

lemma norm_pinv_le (h : IsRightSVD T V) (hr : 0 < r) (hpos : 0 < sing T (r - 1)) :
    ‖pinv T V r‖ ≤ (sing T (r - 1))⁻¹ := by
  rw [← norm_transpose, pinv, Matrix.transpose_mul, Matrix.transpose_transpose, spec_transpose]
  refine norm_mul_spec_le h (inv_nonneg.2 hpos.le) fun i => ?_
  rw [inv_pow, sing_sq]
  have h0 : 0 < lam T (r - 1) := Real.sqrt_pos.1 hpos
  split_ifs with hi
  · have h1 : lam T (r - 1) ≤ lam T i := lam_antitone T (by omega)
    have h2 : 0 < lam T i := h0.trans_le h1
    rw [show lam T i * (lam T i)⁻¹ ^ 2 = (lam T i)⁻¹ by field_simp]
    exact inv_anti₀ h0 h1
  · simpa using h0.le

/-- The projection onto the column space of `[T]_r`. -/
lemma left_isProj (h : IsRightSVD T V) (hpos : ∀ i < r, 0 < lam T i) :
    IsProj (T * pinv T V r) := by
  constructor
  · rw [pinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      spec_transpose, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pinv T V r), pinv_mul h hpos, topProj_mul_pinv h]

lemma left_mul (h : IsRightSVD T V) (hpos : ∀ i < r, 0 < lam T i) :
    T * pinv T V r * T = trunc T V r := by rw [Matrix.mul_assoc, pinv_mul h hpos, trunc]

end Pinv

/-! ### Wedin's bound -/

/-- `‖sin Θ‖` between the top-`r` right singular subspaces spanned by `V` and `W`. -/
noncomputable def sinTheta (V W : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : ℝ :=
  ‖(1 - topProj W r) * topProj V r‖

private lemma wedin_step {A : Matrix (Fin p) (Fin p) ℝ} {B E : Matrix (Fin p) (Fin q) ℝ}
    {Bc : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin p) ℝ} {s t ε : ℝ} (hs : 0 < s) (hR : ‖R‖ ≤ s⁻¹)
    (hA : A = (B * Bc + E) * R) (hB : ‖B‖ ≤ t) (hE : ‖E‖ ≤ ε) : ‖A‖ * s ≤ t * ‖Bc‖ + ε := by
  have h1 : ‖A‖ ≤ (t * ‖Bc‖ + ε) * s⁻¹ := by
    rw [hA]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hR (norm_nonneg _) ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ hE)
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    · exact add_nonneg (mul_nonneg ((norm_nonneg _).trans hB) (norm_nonneg _))
        ((norm_nonneg _).trans hE)
  calc ‖A‖ * s ≤ (t * ‖Bc‖ + ε) * s⁻¹ * s := mul_le_mul_of_nonneg_right h1 hs.le
    _ = t * ‖Bc‖ + ε := by field_simp

lemma norm_sandwich {a b c d : ℕ} {P : Matrix (Fin a) (Fin b) ℝ} {E : Matrix (Fin b) (Fin c) ℝ}
    {Q : Matrix (Fin c) (Fin d) ℝ} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) : ‖P * E * Q‖ ≤ ‖E‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h1 : ‖P * E‖ ≤ ‖E‖ := (Matrix.l2_opNorm_mul _ _).trans
    (by nlinarith [norm_nonneg E, norm_nonneg P])
  nlinarith [norm_nonneg (P * E), norm_nonneg Q, norm_nonneg E]

/-- **Lemma A.10 (Wedin-type bound).** -/
theorem wedin {M Mh : Matrix (Fin m) (Fin p) ℝ} {V Vh : Matrix (Fin p) (Fin p) ℝ} {r : ℕ}
    {ε : ℝ} (hr : 0 < r) (hV : IsRightSVD M V) (hVh : IsRightSVD Mh Vh) (hε : ‖Mh - M‖ ≤ ε)
    (hgap : ε < sing M (r - 1) - sing M r) :
    sinTheta V Vh r ≤ ε / (sing M (r - 1) - sing M r - ε) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  set s := sing M (r - 1) with hs
  set t := sing Mh r with ht
  have ht0 : 0 ≤ t := sing_nonneg _ _
  have hs0 : 0 < s := by linarith [sing_nonneg M r]
  have hts : t ≤ sing M r + ε := (weyl Mh M r).trans (by linarith)
  have hsh : 0 < sing Mh (r - 1) := by
    have h1 := weyl M Mh (r - 1)
    rw [norm_sub_rev] at h1
    linarith [sing_nonneg M r]
  have hpos : ∀ i < r, 0 < lam M i := fun i hi =>
    (Real.sqrt_pos.1 hs0).trans_le (lam_antitone M (by omega))
  have hposh : ∀ i < r, 0 < lam Mh i := fun i hi =>
    (Real.sqrt_pos.1 hsh).trans_le (lam_antitone Mh (by omega))
  set P := topProj V r
  set Pc := 1 - topProj Vh r with hPc
  set R := pinv M V r
  set Q := M * R with hQ
  set Qc := 1 - Mh * pinv Mh Vh r with hQc
  have hP : IsProj P := topProj_isProj hV.orth r
  have hPc' : IsProj Pc := (topProj_isProj hVh.orth r).compl
  have hQ' : IsProj Q := left_isProj hV hpos
  have hQc' : IsProj Qc := (left_isProj hVh hposh).compl
  have hRM : R * M = P := pinv_mul hV hpos
  have hPR : P * R = R := topProj_mul_pinv hV
  have hRn : ‖R‖ ≤ s⁻¹ := norm_pinv_le hV hr hs0
  have hcomm : Qc * Mh = Mh * Pc := by
    rw [hQc, Matrix.sub_mul, Matrix.one_mul, left_mul hVh hposh, hPc, Matrix.mul_sub,
      Matrix.mul_one, trunc]
  have hMPc : ‖Mh * Pc‖ ≤ t := norm_mul_compl_le hVh r
  have hsand : ∀ {a b : ℕ} {X : Matrix (Fin a) (Fin m) ℝ} {W : Matrix (Fin p) (Fin b) ℝ},
      ‖X‖ ≤ 1 → ‖W‖ ≤ 1 → ‖X * (M - Mh) * W‖ ≤ ε := fun h1 h2 =>
    (norm_sandwich h1 h2).trans (by rwa [norm_sub_rev])
  -- the left angle is controlled by the right one
  have hy : ‖Qc * Q‖ * s ≤ t * ‖Pc * P‖ + ε := by
    refine wedin_step (B := Mh * Pc) (Bc := Pc * P) (E := Qc * (M - Mh) * P) (R := R)
      hs0 hRn ?_ hMPc (hsand hQc'.norm_le_one hP.norm_le_one)
    have e1 : Mh * Pc * (Pc * P) = Qc * Mh * P := by
      rw [hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc Mh Pc Pc, hPc'.idem]
    rw [e1, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_assoc _ P R, hPR,
      hQ, Matrix.mul_assoc]
  -- the right angle is controlled by the left one
  have hx : ‖Pc * P‖ * s ≤ t * ‖Qc * Q‖ + ε := by
    refine wedin_step (B := (Mh * Pc)ᵀ) (Bc := Qc * Q) (E := (Q * (M - Mh) * Pc)ᵀ) (R := Rᵀ)
      hs0 (by rwa [norm_transpose]) ?_ (by rwa [norm_transpose])
      (by rw [norm_transpose]; exact hsand hQ'.norm_le_one hPc'.norm_le_one)
    have e0 : (Mh * Pc)ᵀ = Pc * Mhᵀ * Qc := by
      have h1 : Mh * Pc = Qc * Mh * Pc := by rw [hcomm, Matrix.mul_assoc, hPc'.idem]
      rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, hPc'.symm, hQc'.symm, Matrix.mul_assoc]
    have e0' : (Mh * Pc)ᵀ = Pc * Mhᵀ := by rw [Matrix.transpose_mul, hPc'.symm]
    have e1 : (Mh * Pc)ᵀ * (Qc * Q) = Pc * Mhᵀ * Q := by
      rw [e0, ← Matrix.mul_assoc, Matrix.mul_assoc _ Qc Qc, hQc'.idem, ← e0, e0']
    have e2 : (Q * (M - Mh) * Pc)ᵀ = Pc * (Mᵀ - Mhᵀ) * Q := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPc'.symm, hQ'.symm,
        Matrix.transpose_sub, Matrix.mul_assoc]
    have e3 : Q * Rᵀ = Rᵀ := by
      have : R * Q = R := by rw [hQ, ← Matrix.mul_assoc, hRM, hPR]
      rw [← hQ'.symm, ← Matrix.transpose_mul, this]
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_assoc _ Q, e3,
      Matrix.mul_assoc, ← Matrix.transpose_mul, hRM, hP.symm]
  have hden : 0 < s - sing M r - ε := by linarith
  have hden2 : s - sing M r - ε ≤ s - t := by linarith
  change ‖Pc * P‖ ≤ _
  rw [le_div_iff₀ hden]
  have h0 := norm_nonneg (Pc * P)
  rcases le_total ‖Qc * Q‖ ‖Pc * P‖ with hle | hle
  · nlinarith [mul_le_mul_of_nonneg_left hle ht0, mul_le_mul_of_nonneg_left hden2 h0]
  · have h1 : ‖Qc * Q‖ * (s - t) ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left hle ht0]
    have h2 : ‖Pc * P‖ * (s - t) ≤ ‖Qc * Q‖ * (s - t) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hden2 h0]

end JepaIsotropy

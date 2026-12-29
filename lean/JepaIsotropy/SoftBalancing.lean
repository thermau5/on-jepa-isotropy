import JepaIsotropy.Expansion

/-!
# Soft spectral balancing: the rule and its first-order expansion (Section C.11)

`balance c v B` is the rule `S_{c,v}(B)` in the form `B (I + (t_B / r_B) Bᵀ B)^{-1/2}`, normalized
to norm `√r_B`.  `balance_eq_svd` proves that it agrees with (eq:bal_operator) for every compact
singular value decomposition.  `balance_expansion` is (eq:bal_first_order) with an explicit field
`h` and a remainder that is uniform on `‖B‖_F ≥ ρ`.
-/

namespace JepaIsotropy

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p q : ℕ}

/-! ### The rule -/

/-- `t_B = 2 c v / (r_B + v)`. -/
noncomputable def balT (c v r : ℝ) : ℝ := 2 * c * v / (r + v)

/-- The root `(I + s Bᵀ B)^{1/2}`. -/
noncomputable def dampRoot (s : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt (1 + s • gram B)

/-- `B (I + (t_B / r_B) Bᵀ B)^{-1/2}`. -/
noncomputable def damp (c v : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  B * (dampRoot (balT c v (frobSq B) / frobSq B) B)⁻¹

/-- Soft spectral balancing `S_{c,v}(B)`. -/
noncomputable def balance (c v : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  (√(frobSq B) / √(frobSq (damp c v B))) • damp c v B

lemma balance_zero (c v : ℝ) : balance c v (0 : Matrix (Fin m) (Fin p) ℝ) = 0 := by
  simp [balance, damp]

/-! ### The root -/

lemma gram_nonneg (B : Matrix (Fin m) (Fin p) ℝ) : 0 ≤ gram B := (gram_posSemidef B).nonneg

lemma one_add_posDef {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) :
    (1 + s • gram B).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((gram_posSemidef B).smul hs)

lemma dampRoot_mul {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) :
    dampRoot s B * dampRoot s B = 1 + s • gram B :=
  root_mul (one_add_posDef hs B).posSemidef.nonneg

lemma dampRoot_symm (s : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : (dampRoot s B)ᵀ = dampRoot s B :=
  root_symm _

lemma dampRoot_posSemidef (s : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : (dampRoot s B).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

lemma dampRoot_det {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) :
    IsUnit (dampRoot s B).det :=
  root_det (one_add_posDef hs B).posSemidef.nonneg
    ((Matrix.isUnit_iff_isUnit_det _).1 (one_add_posDef hs B).isUnit)

lemma norm_inv_le_one {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A.det)
    (h : ∀ x, nsq x ≤ nsq (A *ᵥ x)) : ‖A⁻¹‖ ≤ 1 := by
  refine opNorm_le zero_le_one fun x => ?_
  have h1 := h (A⁻¹ *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec] at h1
  linarith

lemma nsq_dampRoot {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) :
    nsq (dampRoot s B *ᵥ x) = nsq x + s * nsq (B *ᵥ x) := by
  rw [nsq_mulVec, gram, dampRoot_symm, dampRoot_mul hs, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, nsq_eq_dot, nsq_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma norm_dampRoot_inv {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) :
    ‖(dampRoot s B)⁻¹‖ ≤ 1 := by
  refine norm_inv_le_one (dampRoot_det hs B) fun x => ?_
  rw [nsq_dampRoot hs]
  have := mul_nonneg hs (nsq_nonneg (B *ᵥ x))
  linarith

/-- `‖(I + s G)^{-1/2} - I + (s/2) G‖ ≤ (s ‖G‖)²` with `G = Bᵀ B`. -/
lemma dampRoot_expansion {s : ℝ} (hs : 0 ≤ s) (B : Matrix (Fin m) (Fin p) ℝ) :
    ‖(dampRoot s B)⁻¹ - 1 + (s / 2) • gram B‖ ≤ (s * ‖gram B‖) ^ 2 := by
  have hSS := dampRoot_mul hs B
  have hdet := dampRoot_det hs B
  have hW := norm_dampRoot_inv hs B
  have hps := dampRoot_posSemidef s B
  have hn := nsq_dampRoot hs B
  have hSW := Matrix.mul_nonsing_inv _ hdet
  set S := dampRoot s B with hS
  set W := S⁻¹ with hWd
  set G := gram B with hG
  have hg := norm_nonneg G
  have hpd : (S + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hps
  have hdet1 : IsUnit (S + 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hK : ‖(S + 1)⁻¹‖ ≤ 1 := by
    refine norm_inv_le_one hdet1 fun x => ?_
    have e : nsq ((S + 1) *ᵥ x) = nsq (S *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ x)) + nsq x := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, nsq_eq_dot, nsq_eq_dot, nsq_eq_dot,
        dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (S *ᵥ x) x]
      ring
    have h1 : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hps.dotProduct_mulVec_nonneg x
    have h2 := nsq_nonneg (S *ᵥ x)
    rw [e]; linarith
  have hKr := Matrix.mul_nonsing_inv _ hdet1
  set K := (S + 1)⁻¹ with hKd
  have e1 : S - 1 = (s • G) * K := by
    have : (S - 1) * (S + 1) = s • G := by
      rw [Matrix.sub_mul, Matrix.mul_add, hSS, Matrix.mul_one, Matrix.one_mul]; abel
    rw [← this, Matrix.mul_assoc, hKr, Matrix.mul_one]
  have hsG : ‖s • G‖ = s * ‖G‖ := by rw [norm_smul, Real.norm_of_nonneg hs]
  have b1 : ‖S - 1‖ ≤ s * ‖G‖ := by
    rw [e1]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [hsG]
    exact mul_le_of_le_one_right (by positivity) hK
  have e2 : 1 - W = (S - 1) * W := by rw [Matrix.sub_mul, hSW, Matrix.one_mul]
  have b2 : ‖1 - W‖ ≤ s * ‖G‖ := by
    rw [e2]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hW).trans b1
  have hKl := mul_eq_one_comm.1 hKr
  have e3 : S - 1 - (s / 2) • G = -((1 / 2 : ℝ) • ((s • G) * (K * (S - 1)))) := by
    have h1 : K * (S - 1) = 1 - (2 : ℝ) • K := by
      have : S - 1 = (S + 1) - (2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        rw [two_smul]; abel
      rw [this, Matrix.mul_sub, hKl, Matrix.mul_smul, Matrix.mul_one]
    rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← e1]
    module
  have b3 : ‖S - 1 - (s / 2) • G‖ ≤ 1 / 2 * (s * ‖G‖) ^ 2 := by
    rw [e3, norm_neg, norm_smul]
    have h1 : ‖(s • G) * (K * (S - 1))‖ ≤ (s * ‖G‖) * (s * ‖G‖) := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [hsG]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hK).trans b1
    rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, sq]
    linarith
  have e4 : W - 1 + (s / 2) • G
      = -((S - 1 - (s / 2) • G) * W) + ((s / 2) • G) * (1 - W) := by
    rw [Matrix.sub_mul (S - 1), ← e2, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have b4 : ‖(S - 1 - (s / 2) • G) * W‖ ≤ 1 / 2 * (s * ‖G‖) ^ 2 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW).trans b3)
  have b5 : ‖((s / 2) • G) * (1 - W)‖ ≤ (s / 2 * ‖G‖) * (s * ‖G‖) := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s / 2)]
    exact mul_le_mul_of_nonneg_left b2 (by positivity)
  nlinarith

/-! ### Agreement with (eq:bal_operator) -/

/-- **(eq:bal_operator).**  For a compact singular value decomposition `B = U diag(s) Vᵀ`, the rule
is `√r_B / √(∑ a_i²) · U diag(a) Vᵀ` with `a_i = s_i / √(1 + t_B s_i² / r_B)`. -/
theorem balance_eq_svd {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) {U : Matrix (Fin m) (Fin q) ℝ}
    {V : Matrix (Fin p) (Fin q) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (s : Fin q → ℝ)
    {B : Matrix (Fin m) (Fin p) ℝ} (hB : B = U * Matrix.diagonal s * Vᵀ) {a : Fin q → ℝ}
    (ha : ∀ i, a i = s i / √(1 + balT c v (frobSq B) * s i ^ 2 / frobSq B)) :
    balance c v B = (√(frobSq B) / √(∑ i, a i ^ 2)) • (U * Matrix.diagonal a * Vᵀ) := by
  set w := balT c v (frobSq B) / frobSq B with hw
  have hr := frobSq_nonneg B
  have hw0 : 0 ≤ w := by rw [hw, balT]; positivity
  set e : Fin q → ℝ := fun i => √(1 + w * s i ^ 2) with he
  have hep : ∀ i, 0 < e i := fun i => Real.sqrt_pos.2 (by positivity)
  have hes : ∀ i, e i * e i = 1 + w * s i ^ 2 := fun i => Real.mul_self_sqrt (by positivity)
  have hG : gram B = V * Matrix.diagonal (fun i => s i ^ 2) * Vᵀ := by
    rw [gram, hB]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    rw [show V * (Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Vᵀ)
      = V * (Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Vᵀ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  -- the matrices `I + V (diag f - I) Vᵀ` multiply like the functions `f`
  let N : (Fin q → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun f =>
    1 + V * Matrix.diagonal (fun i => f i - 1) * Vᵀ
  have hN : ∀ f g, N f * N g = N fun i => f i * g i := by
    intro f g
    have h1 : V * Matrix.diagonal (fun i => f i - 1) * Vᵀ
        * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ)
        = V * Matrix.diagonal (fun i => (f i - 1) * (g i - 1)) * Vᵀ := by
      rw [show V * Matrix.diagonal (fun i => f i - 1) * Vᵀ
        * (V * Matrix.diagonal (fun i => g i - 1) * Vᵀ)
        = V * (Matrix.diagonal (fun i => f i - 1) * (Vᵀ * V)
          * Matrix.diagonal (fun i => g i - 1)) * Vᵀ by simp only [Matrix.mul_assoc], hV,
        Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have h2 : (Matrix.diagonal fun i => f i * g i - 1) = Matrix.diagonal (fun i => f i - 1)
        + Matrix.diagonal (fun i => g i - 1) + Matrix.diagonal fun i => (f i - 1) * (g i - 1) := by
      rw [Matrix.diagonal_add, Matrix.diagonal_add]
      congr 1; funext i; ring
    change (1 + _) * (1 + _) = 1 + _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, Matrix.mul_add V, Matrix.mul_add V,
      Matrix.add_mul _ _ Vᵀ, Matrix.add_mul _ _ Vᵀ]
    simp only [Matrix.mul_one, Matrix.one_mul]
    abel
  have hNone : N (fun _ => 1) = 1 := by
    change 1 + _ = _
    simp
  have hNe : 0 ≤ N e := by
    have h1 : N e = (N fun i => √(e i)) * (N fun i => √(e i))ᴴ := by
      have h2 : (N fun i => √(e i))ᴴ = N fun i => √(e i) := by
        change (1 + _)ᴴ = 1 + _
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h2, hN]
      congr 1; funext i; exact (Real.mul_self_sqrt (hep i).le).symm
    rw [h1]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  have hroot : dampRoot w B = N e := by
    refine CFC.sqrt_unique ?_ hNe
    rw [hN, hG]
    change 1 + _ = 1 + _
    congr 1
    have : (Matrix.diagonal fun i => e i * e i - 1)
        = w • Matrix.diagonal fun i => s i ^ 2 := by
      rw [← Matrix.diagonal_smul]
      congr 1; funext i; rw [hes]; simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hinv : (dampRoot w B)⁻¹ = N fun i => (e i)⁻¹ := by
    rw [hroot]
    refine Matrix.inv_eq_right_inv ?_
    rw [hN, ← hNone]
    congr 1; funext i; exact mul_inv_cancel₀ (hep i).ne'
  have hae : ∀ i, a i = s i * (e i)⁻¹ := by
    intro i
    rw [ha, div_eq_mul_inv, he, hw]
    congr 4; ring
  have hdamp : damp c v B = U * Matrix.diagonal a * Vᵀ := by
    rw [damp, ← hw, hinv]
    change B * (1 + _) = _
    rw [Matrix.mul_add, Matrix.mul_one, hB,
      show U * Matrix.diagonal s * Vᵀ * (V * Matrix.diagonal (fun i => (e i)⁻¹ - 1) * Vᵀ)
        = U * (Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal (fun i => (e i)⁻¹ - 1)) * Vᵀ by
          simp only [Matrix.mul_assoc], hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 3; funext i; rw [hae]; ring
  have hsum : frobSq (U * Matrix.diagonal a * Vᵀ) = ∑ i, a i ^ 2 := by
    rw [frobSq_mul_frame hV, frobSq_frame_mul hU, frobSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne' _ hj]
    · simp
  rw [balance, hdamp, hsum]

/-! ### The norm is preserved -/

lemma fn_eq_sqrt (A : Matrix (Fin m) (Fin p) ℝ) : fn A = √(frobSq A) := by
  rw [← fn_sq, Real.sqrt_sq (fn_nonneg A)]

lemma bal_fn_smul (a : ℝ) (A : Matrix (Fin m) (Fin p) ℝ) : fn (a • A) = |a| * fn A := by
  rw [← Real.norm_eq_abs]; exact norm_smul a (ofM A)

lemma fn_balance_le (c v : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) : fn (balance c v B) ≤ fn B := by
  rw [balance, bal_fn_smul, ← fn_eq_sqrt, ← fn_eq_sqrt,
    abs_of_nonneg (div_nonneg (fn_nonneg _) (fn_nonneg _))]
  rcases eq_or_ne (fn (damp c v B)) 0 with h | h
  · rw [h, mul_zero]; exact fn_nonneg _
  · rw [div_mul_cancel₀ _ h]

/-! ### The expansion -/

/-- Restoring the norm of `b` after the step `b' = b + v y + O(v²)`. -/
lemma normalize_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b b' y : E}
    {v Y K ρ : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hρ : 0 < ρ) (hb : ρ ≤ ‖b‖) (hy : ‖y‖ ≤ Y)
    (he : ‖b' - b - v • y‖ ≤ K * v ^ 2) :
    ‖(‖b‖ / ‖b'‖) • b' - b - v • (y - (⟪b, y⟫ / ‖b‖ ^ 2) • b)‖
      ≤ (2 * K + 3 * (Y + K) ^ 2 / ρ) * v ^ 2 := by
  have hR : 0 < ‖b‖ := hρ.trans_le hb
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans he
    by_contra h
    push Not at h
    have : K * v ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  set R := ‖b‖ with hRd
  set R' := ‖b'‖ with hR'd
  set u : E := R'⁻¹ • b' with hu
  have hu1 : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_le_one
  have hbu : b' = R' • u := by
    rcases eq_or_ne b' 0 with h | h
    · rw [hu, h, smul_zero, smul_zero]
    · rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  set e := b' - b - v • y with hed
  set β := ⟪b, y⟫ / R ^ 2 with hβ
  have hbb : b' - b = v • y + e := by rw [hed]; abel
  have hδ : ‖b' - b‖ ≤ (Y + K) * v := by
    rw [hbb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hv.le]
    nlinarith [mul_le_mul_of_nonneg_left hy hv.le, mul_nonneg hK hv.le]
  have hRR : |R' - R| ≤ (Y + K) * v := (abs_norm_sub_norm_le b' b).trans hδ
  have hsq : R' ^ 2 - R ^ 2 = 2 * v * ⟪b, y⟫ + 2 * ⟪b, e⟫ + ‖b' - b‖ ^ 2 := by
    have h1 : b' = b + (b' - b) := by abel
    have h2 : R' ^ 2 = R ^ 2 + 2 * ⟪b, b' - b⟫ + ‖b' - b‖ ^ 2 := by
      rw [hR'd]; nth_rewrite 1 [h1]; exact norm_add_sq_real _ _
    rw [h2, hbb, inner_add_right, inner_smul_right, ← hbb]; ring
  have hβR : β * R ^ 2 = ⟪b, y⟫ := by rw [hβ]; field_simp
  have hin : |⟪b, e⟫| ≤ R * (K * v ^ 2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he hR.le)
  have hsq1 : ‖b' - b‖ ^ 2 ≤ ((Y + K) * v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hsq2 : (R' - R) ^ 2 ≤ ((Y + K) * v) ^ 2 := by
    rw [← sq_abs (R' - R)]; exact pow_le_pow_left₀ (abs_nonneg _) hRR 2
  -- the change of the norm
  have hmain : |R - R' + v * β * R| ≤ K * v ^ 2 + (Y + K) ^ 2 * v ^ 2 / R := by
    have h1 : (R - R' + v * β * R) * (2 * R) = (R' - R) ^ 2 - ‖b' - b‖ ^ 2 - 2 * ⟪b, e⟫ := by
      have : v * β * R * (2 * R) = 2 * v * ⟪b, y⟫ := by rw [← hβR]; ring
      rw [add_mul, this]; linarith
    have h2 : |R - R' + v * β * R| * (2 * R)
        ≤ 2 * ((Y + K) * v) ^ 2 + 2 * (R * (K * v ^ 2)) := by
      have h3 : |(R - R' + v * β * R) * (2 * R)| = |R - R' + v * β * R| * (2 * R) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]
      rw [← h3, h1]
      have h4 := abs_le.1 hin
      have h5 := sq_nonneg (R' - R)
      have h6 := sq_nonneg ‖b' - b‖
      have h7 := sq_nonneg ((Y + K) * v)
      rw [abs_le]; constructor <;> linarith
    have h8 : K * v ^ 2 + (Y + K) ^ 2 * v ^ 2 / R
        = (2 * ((Y + K) * v) ^ 2 + 2 * (R * (K * v ^ 2))) / (2 * R) := by field_simp; ring
    rw [h8, le_div_iff₀ (by positivity)]
    exact h2
  have hβle : |β| * R ≤ Y := by
    have h1 : |⟪b, y⟫| ≤ R * Y := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hy hR.le)
    rw [hβ, abs_div, abs_of_pos (by positivity : 0 < R ^ 2)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hbR : ‖b - R • u‖ ≤ 2 * ((Y + K) * v) := by
    have h1 : b - R • u = (R' - R) • u - (b' - b) := by
      rw [sub_smul, ← hbu]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul hRR hu1 (norm_nonneg _) (by positivity)
    linarith
  have hdec : (R / R') • b' - b - v • (y - β • b)
      = (R - R' + v * β * R) • u + e + (v * β) • (b - R • u) := by
    have h1 : (R / R') • b' = R • u := by rw [hu, smul_smul, div_eq_mul_inv]
    have h2 : e = R' • u - b - v • y := by rw [hed, ← hbu]
    rw [h1, h2]; module
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have t0 := norm_add_le ((R - R' + v * β * R) • u) e
  have t1 : ‖(R - R' + v * β * R) • u‖ ≤ K * v ^ 2 + (Y + K) ^ 2 * v ^ 2 / R := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu1).trans hmain
  have t2 : ‖(v * β) • (b - R • u)‖ ≤ 2 * (Y + K) ^ 2 * v ^ 2 / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hv]
    have h1 : v * |β| ≤ v * Y / R := by
      rw [le_div_iff₀ hR, mul_assoc]; exact mul_le_mul_of_nonneg_left hβle hv.le
    refine (mul_le_mul h1 hbR (norm_nonneg _) (by positivity)).trans ?_
    have h2 : v * Y / R * (2 * ((Y + K) * v)) = 2 * (Y * (Y + K)) * v ^ 2 / R := by ring
    rw [h2]
    have h3 : Y * (Y + K) ≤ (Y + K) ^ 2 := by nlinarith
    gcongr
  have t3 : 3 * (Y + K) ^ 2 * v ^ 2 / R ≤ 3 * (Y + K) ^ 2 / ρ * v ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hρ hb
  have t4 : (Y + K) ^ 2 * v ^ 2 / R + 2 * (Y + K) ^ 2 * v ^ 2 / R
      = 3 * (Y + K) ^ 2 * v ^ 2 / R := by ring
  linarith

/-- The field `h(B) = (B Bᵀ B - ϱ(B) B) / r_B²` of (eq:bal_field), with
`ϱ(B) = Tr((Bᵀ B)²) / r_B`. -/
noncomputable def balField (B : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  (frobSq B ^ 2)⁻¹ • (B * gram B - ((gram B * gram B).trace / frobSq B) • B)

lemma norm_gram_le (B : Matrix (Fin m) (Fin p) ℝ) : ‖gram B‖ ≤ frobSq B := by
  rw [gram, ← fn_sq, sq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [norm_transpose]
  exact mul_le_mul (opNorm_le_fn B) (opNorm_le_fn B) (norm_nonneg _) (fn_nonneg _)

lemma bal_inner_ofM (A B : Matrix (Fin m) (Fin p) ℝ) : ⟪ofM A, ofM B⟫ = (Aᵀ * B).trace := inner_eq _ _

/-- **(eq:bal_first_order).**  `S_{c,v}(B) = B - c v h(B) + O(v²)`, uniformly on `‖B‖_F ≥ ρ`. -/
theorem balance_expansion {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) :
    ∃ C ≥ 0, ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ B : Matrix (Fin m) (Fin p) ℝ, ρ ≤ fn B →
      fn (balance c v B - B + (c * v) • balField B) ≤ C * v ^ 2 := by
  set K := (4 * c ^ 2 + c) / ρ ^ 3 with hK
  set Y := c / ρ with hY
  refine ⟨2 * K + 3 * (Y + K) ^ 2 / ρ, by positivity, fun v hv hv1 B hB => ?_⟩
  have hR : 0 < fn B := hρ.trans_le hB
  have hr : 0 < frobSq B := by rw [← fn_sq]; positivity
  set r := frobSq B with hrd
  have hrf : fn B ^ 2 = r := fn_sq B
  set s := balT c v r / r with hs
  have hs0 : 0 ≤ s := by rw [hs, balT]; positivity
  have hs1 : s ≤ 2 * c * v / r ^ 2 := by
    rw [hs, balT, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hg := norm_gram_le B
  rw [← hrd] at hg
  have hBG : fn (B * gram B) ≤ fn B * r :=
    (fn_mul_right _ _).trans (mul_le_mul_of_nonneg_left hg hR.le)
  set y := ofM (-(c / r ^ 2) • (B * gram B)) with hy
  have hynorm : ‖y‖ ≤ Y := by
    have h1 : ‖y‖ = c / r ^ 2 * fn (B * gram B) := by
      rw [hy]
      change fn (-(c / r ^ 2) • (B * gram B)) = _
      rw [bal_fn_smul, abs_neg, abs_of_nonneg (by positivity)]
    rw [h1]
    calc c / r ^ 2 * fn (B * gram B) ≤ c / r ^ 2 * (fn B * r) :=
          mul_le_mul_of_nonneg_left hBG (by positivity)
      _ = c / fn B := by rw [← hrf]; field_simp
      _ ≤ Y := div_le_div_of_nonneg_left hc hρ hB
  have herr : ‖ofM (damp c v B) - ofM B - v • y‖ ≤ K * v ^ 2 := by
    have hexp := dampRoot_expansion hs0 B
    have e1 : ofM (damp c v B) - ofM B - v • y
        = ofM (B * ((dampRoot s B)⁻¹ - 1 + (s / 2) • gram B)
            + (c * v / r ^ 2 - s / 2) • (B * gram B)) := by
      have : damp c v B - B - v • (-(c / r ^ 2) • (B * gram B))
          = B * ((dampRoot s B)⁻¹ - 1 + (s / 2) • gram B)
            + (c * v / r ^ 2 - s / 2) • (B * gram B) := by
        rw [damp, ← hrd, ← hs, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
        module
      exact congrArg ofM this
    rw [e1]
    refine (fn_add_le _ _).trans ?_
    have h1 : fn (B * ((dampRoot s B)⁻¹ - 1 + (s / 2) • gram B))
        ≤ fn B * (2 * c * v / r) ^ 2 := by
      refine (fn_mul_right _ _).trans (mul_le_mul_of_nonneg_left (hexp.trans ?_) hR.le)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc s * ‖gram B‖ ≤ 2 * c * v / r ^ 2 * r :=
            mul_le_mul hs1 hg (norm_nonneg _) (by positivity)
        _ = 2 * c * v / r := by field_simp
    have h2 : |c * v / r ^ 2 - s / 2| ≤ c * v ^ 2 / r ^ 3 := by
      have h3 : c * v / r ^ 2 - s / 2 = c * v ^ 2 / (r ^ 2 * (r + v)) := by
        rw [hs, balT]; field_simp; ring
      rw [h3, abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [mul_pos (pow_pos hr 2) hv]
    have h4 : fn ((c * v / r ^ 2 - s / 2) • (B * gram B)) ≤ c * v ^ 2 / r ^ 3 * (fn B * r) := by
      rw [bal_fn_smul]; exact mul_le_mul h2 hBG (fn_nonneg _) (by positivity)
    have h5 : fn B * (2 * c * v / r) ^ 2 + c * v ^ 2 / r ^ 3 * (fn B * r)
        = (4 * c ^ 2 + c) / fn B ^ 3 * v ^ 2 := by
      rw [← hrf]; field_simp; ring
    have h6 : (4 * c ^ 2 + c) / fn B ^ 3 ≤ K :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hρ.le hB 3)
    calc _ ≤ _ := add_le_add h1 h4
      _ = _ := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  have hmain := normalize_expansion hv hv1 hρ hB hynorm herr
  have hin : ⟪ofM B, y⟫ = -(c / r ^ 2) * (gram B * gram B).trace := by
    rw [hy, bal_inner_ofM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, ← gram]
  have e2 : (‖ofM B‖ / ‖ofM (damp c v B)‖) • ofM (damp c v B) - ofM B
      - v • (y - (⟪ofM B, y⟫ / ‖ofM B‖ ^ 2) • ofM B)
      = ofM (balance c v B - B + (c * v) • balField B) := by
    rw [hin, show ‖ofM B‖ ^ 2 = r from hrf]
    have : (fn B / fn (damp c v B)) • damp c v B - B - v • (-(c / r ^ 2) • (B * gram B)
        - (-(c / r ^ 2) * (gram B * gram B).trace / r) • B)
        = balance c v B - B + (c * v) • balField B := by
      rw [balance, ← fn_eq_sqrt, ← fn_eq_sqrt, balField, ← hrd]
      simp only [smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring
    exact congrArg ofM this
  rw [e2] at hmain
  exact hmain

end JepaIsotropy

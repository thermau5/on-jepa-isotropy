import JepaIsotropy.Guarantees

/-!
# Rank growth, heterogeneity and balancing
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m p d : ℕ}

/-! ### Spectra -/

lemma sum_fin_ite (a : ℕ → ℝ) (r : ℕ) (hr : r < p) :
    (∑ i : Fin p, if (i : ℕ) < r + 1 then a i else 0)
      = (∑ i : Fin p, if (i : ℕ) < r then a i else 0) + a r := by
  have h : ∀ i : Fin p, (if (i : ℕ) < r + 1 then a i else 0)
      = (if (i : ℕ) < r then a i else 0) + if i = ⟨r, hr⟩ then a r else 0 := by
    intro i
    rcases lt_trichotomy (i : ℕ) r with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, Fin.ext_iff, h.ne]
    · simp [h, Fin.ext_iff]
    · simp [Fin.ext_iff, h.ne', not_lt.2 h.le, show ¬ (i : ℕ) < r + 1 by omega]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]

/-- An ordered diagonalization of the Gram matrix determines the eigenvalues. -/
theorem lam_eq_of_spec {T : Matrix (Fin m) (Fin p) ℝ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ i, 0 ≤ a i)
    (h : gram T = U * Matrix.diagonal (fun i : Fin p => a i) * Uᵀ) (i : ℕ) (hi : i < p) :
    lam T i = a i := by
  have tr : ∀ P : Matrix (Fin p) (Fin p) ℝ,
      (P * gram T).trace = ∑ i : Fin p, (Uᵀ * P * U) i i * a i := by
    intro P
    rw [h, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have key : ∀ r, (∑ i : Fin p, if (i : ℕ) < r then lam T i else 0)
      = ∑ i : Fin p, if (i : ℕ) < r then a i else 0 := by
    intro r
    apply le_antisymm
    · obtain ⟨V, hV⟩ := exists_isRightSVD T
      obtain ⟨w0, w1, w2⟩ := proj_weights hU (topProj_isProj hV.orth r)
      rw [← trace_topProj_mul_gram hV, tr]
      refine sum_weight_le ha h0 w0 w1 ?_
      rw [w2, trace_topProj hV.orth]
      exact_mod_cast min_le_left r p
    · have h1 := kyFan (T := T) (topProj_isProj hU r) (r := r)
        (by rw [trace_topProj hU]; exact_mod_cast min_le_left r p)
      refine le_trans (le_of_eq ?_) h1
      rw [tr, topProj, show Uᵀ * (U * Matrix.diagonal (fun i : Fin p =>
        if (i : ℕ) < r then (1 : ℝ) else 0) * Uᵀ) * U = (Uᵀ * U) * Matrix.diagonal
        (fun i : Fin p => if (i : ℕ) < r then (1 : ℝ) else 0) * (Uᵀ * U) by
          simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diagonal_apply_eq]
      split_ifs <;> simp
  have h1 := key (i + 1)
  rw [sum_fin_ite _ i hi, sum_fin_ite _ i hi, key i] at h1
  linarith

/-- `T` and `Tᵀ` have the same singular values. -/
theorem sing_transpose (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : sing Tᵀ i = sing T i := by
  have key : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ), sing Aᵀ i ≤ sing A i := by
    intro a b A
    obtain ⟨V, hV⟩ := exists_isRightSVD A
    have h := sing_le_norm_sub (T := Aᵀ) (C := (trunc A V i)ᵀ) (r := i)
      (by rw [Matrix.rank_transpose]; exact rank_trunc_le A V i)
    rw [← Matrix.transpose_sub, norm_transpose] at h
    refine h.trans ?_
    have := norm_mul_compl_le hV i
    rwa [Matrix.mul_sub, Matrix.mul_one] at this
  exact le_antisymm (key T) (by simpa using key Tᵀ)

lemma lam_transpose (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : lam Tᵀ i = lam T i := by
  rw [← sing_sq, ← sing_sq, sing_transpose]

lemma lam_trunc {T : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) {r i : ℕ} (hi : i < r) (hp : i < p) :
    lam (trunc T V r) i = lam T i := by
  have h1 : gram (trunc T V r)
      = V * Matrix.diagonal (fun j : Fin p => if (j : ℕ) < r then lam T j else 0) * Vᵀ := by
    rw [gram, trunc, Matrix.transpose_mul, (topProj_isProj h.orth r).symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ, ← gram, h.spec, ← spec, topProj, ← spec, spec_mul h.orth,
      spec_mul h.orth, spec]
    congr 3
    funext j
    split_ifs <;> simp
  have h2 := lam_eq_of_spec h.orth (a := fun j => if j < r then lam T j else 0) ?_ ?_ h1 i hp
  · simpa [hi] using h2
  · intro a b hab
    dsimp only
    split_ifs with h3 h4
    · exact lam_antitone T hab
    · omega
    · exact lam_nonneg T a
    · exact le_rfl
  · intro j
    split_ifs
    · exact lam_nonneg T j
    · exact le_rfl

/-- **Lemma 3.2 (rank of the JEPA solution)**: `rank B_r = min(r, rank T_K)`. -/
theorem rank_rrr {T : Matrix (Fin m) (Fin p) ℝ} {V R : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD T V) (hR : IsUnit R.det) (r : ℕ) :
    (rrr T V R r).rank = min r T.rank := by
  have e : (rrr T V R r).rank = (trunc T V r).rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hR)
  rw [e]
  refine le_antisymm (le_min (rank_trunc_le T V r) (Matrix.rank_mul_le_left _ _)) ?_
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have hp : (trunc T V r).rank < p := hlt.2.trans_le (by simpa using T.rank_le_width)
  have h1 := lam_trunc h hlt.1 hp
  rw [lam_eq_zero_of_rank_le le_rfl le_rfl] at h1
  exact (lam_pos_of_lt_rank hlt.2).ne h1

/-! ### Rank growth and saturation -/

/-- `T_K` stacks the blocks `M_1, …, M_K`. -/
def stack (M : ℕ → Matrix (Fin d) (Fin p) ℝ) (K : ℕ) : Matrix (Fin (K * d)) (Fin p) ℝ :=
  Matrix.of fun a i => M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 i

/-- The predictive rank `r_pop(K)`. -/
noncomputable def rpop (M : ℕ → Matrix (Fin d) (Fin p) ℝ) (K : ℕ) : ℕ := (stack M K).rank

variable (M : ℕ → Matrix (Fin d) (Fin p) ℝ)

lemma mem_ker_stack (K : ℕ) (x : Fin p → ℝ) :
    x ∈ LinearMap.ker (stack M K).mulVecLin ↔ ∀ k < K, M k *ᵥ x = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h k hk
    funext j
    have h1 := congrFun h (finProdFinEquiv (⟨k, hk⟩, j))
    simp only [Matrix.mulVec, dotProduct, stack, Matrix.of_apply, Equiv.symm_apply_apply] at h1
    exact h1
  · intro h
    funext a
    exact congrFun (h _ (finProdFinEquiv.symm a).1.2) (finProdFinEquiv.symm a).2

/-- `H_K = ∑ M_kᵀ M_k`. -/
lemma gram_stack (K : ℕ) : gram (stack M K) = ∑ k ∈ range K, (M k)ᵀ * M k := by
  ext i j
  rw [Finset.sum_range, Matrix.sum_apply, gram, Matrix.mul_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [stack, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Equiv.symm_apply_apply]

lemma ker_stack_succ (K : ℕ) : LinearMap.ker (stack M (K + 1)).mulVecLin
    = LinearMap.ker (stack M K).mulVecLin ⊓ LinearMap.ker (M K).mulVecLin := by
  ext x
  rw [Submodule.mem_inf, mem_ker_stack, mem_ker_stack, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h K (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact h1 k h
    · exact h2

lemma rank_add_ker {a : ℕ} (A : Matrix (Fin a) (Fin p) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = p := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  simpa using h

/-- **Proposition 3.4 (rank growth), monotonicity.** -/
theorem rank_growth_mono (K : ℕ) : rpop M K ≤ rpop M (K + 1) := by
  have h1 := rank_add_ker (stack M K)
  have h2 := rank_add_ker (stack M (K + 1))
  have h3 : Module.finrank ℝ (LinearMap.ker (stack M (K + 1)).mulVecLin)
      ≤ Module.finrank ℝ (LinearMap.ker (stack M K).mulVecLin) := by
    rw [ker_stack_succ]
    exact Submodule.finrank_mono inf_le_left
  rw [rpop, rpop]
  omega

/-- **Proposition 3.4 (rank growth), strict growth under complementarity.** The added block is `M K`. -/
theorem rank_growth_strict (K : ℕ) : rpop M K < rpop M (K + 1) ↔
    ¬ LinearMap.ker (stack M K).mulVecLin ≤ LinearMap.ker (M K).mulVecLin := by
  have h1 := rank_add_ker (stack M K)
  have h2 := rank_add_ker (stack M (K + 1))
  rw [ker_stack_succ] at h2
  rw [rpop, rpop]
  constructor
  · intro h hle
    rw [inf_eq_left.2 hle] at h2
    omega
  · intro h
    have h3 := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 h)
    omega

/-- **Corollary 3.5 (saturation).** -/
theorem saturation : ∃ Ks, rpop M Ks ≤ p ∧ ∀ K, Ks ≤ K → rpop M K = rpop M Ks := by
  have hle : ∀ K, rpop M K ≤ p := fun K => by simpa [rpop] using (stack M K).rank_le_width
  have hbdd : BddAbove (Set.range (rpop M)) := ⟨p, by rintro _ ⟨K, rfl⟩; exact hle K⟩
  obtain ⟨Ks, hKs⟩ := Nat.sSup_mem (Set.range_nonempty (rpop M)) hbdd
  refine ⟨Ks, hle Ks, fun K hK => le_antisymm ?_ (monotone_nat_of_le_succ (rank_growth_mono M) hK)⟩
  rw [hKs]
  exact le_csSup hbdd ⟨K, rfl⟩

/-! ### Heterogeneity -/

/-- The heterogeneity level: the smallest nonzero eigenvalue of `H_K`. -/
noncomputable def lamHet (T : Matrix (Fin m) (Fin p) ℝ) : ℝ := lam T (T.rank - 1)

/-- **Proposition 3.8 (heterogeneity controls predictive-subspace identifiability).** -/
theorem heterogeneity_identifiability {T Th : Matrix (Fin m) (Fin p) ℝ}
    {V Vh : Matrix (Fin p) (Fin p) ℝ} {η : ℝ} (hr : 0 < T.rank) (hV : IsRightSVD T V)
    (hVh : IsRightSVD Th Vh) (hη : ‖Th - T‖ ≤ η) (hη' : η < √(lamHet T)) :
    sinTheta V Vh T.rank ≤ η / (√(lamHet T) - η) := by
  have h0 : sing T T.rank = 0 := by
    rw [sing, lam_eq_zero_of_rank_le le_rfl le_rfl, Real.sqrt_zero]
  have h := wedin hr hV hVh hη (by rw [h0, sub_zero]; exact hη')
  rwa [h0, sub_zero] at h

section FeatureGain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Fin m → ℝ} {Z : Ω → Fin p → ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}

/-- The predictors that see only the projection `P` of the whitened context. -/
def restricted (m : ℕ) (P R : Matrix (Fin p) (Fin p) ℝ) : Set (Matrix (Fin m) (Fin p) ℝ) :=
  {B | ∃ C : Matrix (Fin m) (Fin p) ℝ, B = C * P * R⁻¹}

lemma mse_restricted (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hR : IsUnit R.det)
    (hRR : R * Rᵀ = moment μ Z Z) {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P) (K : ℕ)
    {B : Matrix (Fin m) (Fin p) ℝ} (hB : B ∈ restricted m P R)
    (hmin : IsMinOn (risk K μ Y Z) (restricted m P R) B) :
    risk K μ Y Z B = (mse μ Y Z (ols μ Y Z)
      + frobSq (whitenedOLS μ Y Z R * (1 - P))) / K := by
  set T := whitenedOLS μ Y Z R with hT
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have key : ∀ C : Matrix (Fin m) (Fin p) ℝ, mse μ Y Z (C * P * R⁻¹)
      = mse μ Y Z (ols μ Y Z) + (frobSq ((C - T) * P) + frobSq (T * (1 - P))) := by
    intro C
    have e1 : (C * P - T) * P = (C - T) * P := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hP.idem, ← Matrix.sub_mul]
    have e2 : (C * P - T) * (1 - P) = -(T * (1 - P)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub (C * P), Matrix.mul_one, Matrix.mul_assoc, hP.idem,
        sub_self, zero_sub]
    rw [mse_eq hY hZ hR hRR, Matrix.mul_assoc _ R⁻¹, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one,
      ← hT, frobSq_split _ hP, e1, e2, frobSq_neg]
  apply le_antisymm
  · have h1 := hmin (show T * P * R⁻¹ ∈ restricted m P R from ⟨T, rfl⟩)
    refine le_trans h1 (le_of_eq ?_)
    change mse μ Y Z (T * P * R⁻¹) / K = _
    rw [key, sub_self, Matrix.zero_mul]
    simp [frobSq]
  · obtain ⟨C, rfl⟩ := hB
    rw [risk, key]
    exact div_le_div_of_nonneg_right (by linarith [frobSq_nonneg ((C - T) * P)]) hK

lemma quad_ge_lamHet {T : Matrix (Fin m) (Fin p) ℝ} {v : Fin p → ℝ} (hv : nsq v = 1)
    (hrow : ∃ w, v = Tᵀ *ᵥ w) : lamHet T ≤ v ⬝ᵥ (gram T *ᵥ v) := by
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  obtain ⟨w, hw⟩ := hrow
  have hPv : topProj V T.rank *ᵥ v = v := by
    have h1 := congrArg Matrix.transpose (mul_topProj_of_rank_le hV le_rfl)
    rw [Matrix.transpose_mul, (topProj_isProj hV.orth _).symm] at h1
    rw [hw, Matrix.mulVec_mulVec, h1]
  have hVt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose, hV.orth']
  have hzero : ∀ i : Fin p, ¬ (i : ℕ) < T.rank → (Vᵀ *ᵥ v) i = 0 := by
    intro i hi
    have h1 : Vᵀ *ᵥ v = Matrix.diagonal (fun i : Fin p =>
        if (i : ℕ) < T.rank then (1 : ℝ) else 0) *ᵥ (Vᵀ *ᵥ v) := by
      conv_lhs => rw [← hPv]
      rw [topProj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hV.orth, Matrix.one_mul]
    rw [h1, Matrix.mulVec_diagonal, ite_eq_right hi, zero_mul]
  have h1 := nsq_mul_spec hV (fun _ => 1) v
  rw [spec_one hV.orth, Matrix.mul_one] at h1
  rw [← nsq_mulVec, h1]
  calc lamHet T = lamHet T * nsq (Vᵀ *ᵥ v) := by rw [nsq_orth hVt, hv, mul_one]
    _ ≤ _ := by
      rw [nsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : (i : ℕ) < T.rank
      · have h2 : lamHet T ≤ lam T i := lam_antitone T (by omega)
        simpa using mul_le_mul_of_nonneg_right h2 (sq_nonneg ((Vᵀ *ᵥ v) i))
      · simp [hzero i hi]

/-- **Corollary 3.10 (risk reduction per feature), added direction.**  `P` projects onto `S`, and `P + v vᵀ`
projects onto the span of `S` and `v`. -/
theorem feature_gain {K : ℕ} (hK : 0 < K) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hR : IsUnit R.det)
    (hRR : R * Rᵀ = moment μ Z Z) {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    {v : Fin p → ℝ} (hv : nsq v = 1) (hPv : P *ᵥ v = 0)
    (hrow : ∃ w, v = (whitenedOLS μ Y Z R)ᵀ *ᵥ w) {B B' : Matrix (Fin m) (Fin p) ℝ}
    (hB : B ∈ restricted m P R) (hmin : IsMinOn (risk K μ Y Z) (restricted m P R) B)
    (hB' : B' ∈ restricted m (P + vecMulVec v v) R)
    (hmin' : IsMinOn (risk K μ Y Z) (restricted m (P + vecMulVec v v) R) B') :
    risk K μ Y Z B - risk K μ Y Z B' = v ⬝ᵥ (gram (whitenedOLS μ Y Z R) *ᵥ v) / K ∧
      lamHet (whitenedOLS μ Y Z R) / K ≤ v ⬝ᵥ (gram (whitenedOLS μ Y Z R) *ᵥ v) / K ∧
      0 < lamHet (whitenedOLS μ Y Z R) / K := by
  set T := whitenedOLS μ Y Z R with hT
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hvP : v ᵥ* P = 0 := by rw [← Matrix.mulVec_transpose, hP.symm, hPv]
  have hvv : v ⬝ᵥ v = 1 := by rw [← nsq_eq_dot, hv]
  have hP' : IsProj (P + vecMulVec v v) := by
    constructor
    · rw [Matrix.transpose_add, hP.symm, Matrix.transpose_vecMulVec]
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP.idem, Matrix.mul_vecMulVec, hPv,
        Matrix.vecMulVec_mul, hvP, Matrix.vecMulVec_mul_vecMulVec, hvv]
      simp
  refine ⟨?_, div_le_div_of_nonneg_right (quad_ge_lamHet hv hrow) hK'.le, ?_⟩
  · rw [mse_restricted hY hZ hR hRR hP K hB hmin, mse_restricted hY hZ hR hRR hP' K hB' hmin',
      ← hT, ← sub_div]
    congr 1
    have h1 := frobSq_split T hP
    have h2 := frobSq_split T hP'
    have h3 : (vecMulVec v v * gram T).trace = v ⬝ᵥ (gram T *ᵥ v) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [frobSq_mul_proj T hP] at h1
    rw [frobSq_mul_proj T hP', Matrix.add_mul, Matrix.trace_add, h3] at h2
    linarith
  · refine div_pos (lam_pos_of_lt_rank ?_) hK'
    have h0 : T.rank ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := hrow
      have hT0 : T = 0 := norm_eq_zero.1 (by
        rw [norm_eq_sing_zero, sing, lam_eq_zero_of_rank_le h0.le le_rfl, Real.sqrt_zero])
      rw [hT0] at hw
      simp [hw, nsq] at hv
    omega

/-- **Corollary 3.10 (risk reduction per feature), oracle risk.** -/
theorem oracle_feature_gain (K : ℕ) {r : ℕ} (hr : r < p) :
    oracleRisk K μ Y Z R r - oracleRisk K μ Y Z R (r + 1)
      = sing (whitenedOLS μ Y Z R) r ^ 2 / K := by
  rw [oracleRisk, oracleRisk, tail_eq, tail_eq, sum_fin_ite _ r hr, sing_sq, ← sub_div]
  congr 1
  ring

end FeatureGain

/-! ### Post-saturation balancing -/

/-- The effective rank `Tr(H_K) / λ₁(H_K)`. -/
noncomputable def reff (T : Matrix (Fin m) (Fin p) ℝ) : ℝ := (gram T).trace / lam T 0

/-- **Corollary A.8 (post-saturation balancing), (i).** -/
theorem balancing_factor {T : Matrix (Fin m) (Fin p) ℝ} (hd : 0 < d) (hr : T.rank = d) (K : ℕ) :
    d * lam T 0 / K = (gram T).trace / K * (d / reff T) ∧ reff T ≤ d ∧
      (reff T = d ↔ lam T 0 = lam T (d - 1)) := by
  have h0 : 0 < lam T 0 := lam_pos_of_lt_rank (by omega)
  have hdp : d ≤ p := by rw [← hr]; simpa using T.rank_le_width
  have hsum := sum_lam_eq_of_rank_le hdp hr.le
  have hle : ∀ i ∈ range d, lam T i ≤ lam T 0 := fun i _ => lam_antitone T (Nat.zero_le i)
  have hcard : ∑ _i ∈ range d, lam T 0 = d * lam T 0 := by simp
  have htr : 0 < (gram T).trace := by
    rw [← hsum]
    exact Finset.sum_pos (fun i hi => lam_pos_of_lt_rank (by rw [hr]; simpa using hi))
      ⟨0, by simpa using hd⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [reff]
    field_simp
  · rw [reff, div_le_iff₀ h0, ← hsum, ← hcard]
    exact Finset.sum_le_sum hle
  · rw [reff, div_eq_iff h0.ne', ← hsum, ← hcard, Finset.sum_eq_sum_iff_of_le hle]
    constructor
    · exact fun h => (h (d - 1) (Finset.mem_range.2 (by omega))).symm
    · intro h i hi
      refine le_antisymm (hle i hi) ?_
      rw [h]
      exact lam_antitone T (by have := Finset.mem_range.1 hi; omega)

/-- **Corollary A.8 (post-saturation balancing), (ii).** -/
theorem balancing_added_block {m' : ℕ} {T : Matrix (Fin m) (Fin p) ℝ}
    {T' : Matrix (Fin m') (Fin p) ℝ} {b ν : ℝ} {v : Fin p → ℝ} (hb : 0 < b) (hv : nsq v = 1)
    (hev : gram T *ᵥ v = ν • v) (hν : ν ≤ lam T 0 - b)
    (hT' : gram T' = gram T + b • vecMulVec v v) : reff T' = reff T + b / lam T 0 := by
  have hvv : v ⬝ᵥ v = 1 := by rw [← nsq_eq_dot, hv]
  have quad : ∀ x, nsq (T' *ᵥ x) = nsq (T *ᵥ x) + b * (v ⬝ᵥ x) ^ 2 := by
    intro x
    have e : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
      funext i
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [nsq_mulVec, nsq_mulVec, hT', Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, e,
      dotProduct_smul, dotProduct_smul, dotProduct_comm x v]
    simp only [smul_eq_mul]
    ring
  have hν0 : 0 ≤ ν := by
    have h1 := nsq_nonneg (T *ᵥ v)
    rw [nsq_mulVec, hev, dotProduct_smul, hvv] at h1
    simpa using h1
  have h0 : 0 < lam T 0 := by linarith
  have hnorm : ∀ {a : ℕ} (A : Matrix (Fin a) (Fin p) ℝ), ‖A‖ ^ 2 = lam A 0 := fun A => by
    rw [norm_eq_sing_zero, sing_sq]
  have htop : lam T' 0 = lam T 0 := by
    apply le_antisymm
    · have h1 : ‖T'‖ ≤ ‖T‖ := by
        refine opNorm_le (norm_nonneg _) fun x => ?_
        obtain ⟨a, ha⟩ : ∃ a, a = v ⬝ᵥ x := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y, y = x - a • v := ⟨_, rfl⟩
        have hvy : v ⬝ᵥ y = 0 := by
          rw [hy, dotProduct_sub, dotProduct_smul, hvv, ← ha]
          simp
        have hx : x = a • v + y := by rw [hy]; abel
        have e1 : nsq x = a ^ 2 + nsq y := by
          rw [hx, nsq_eq_dot, nsq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hvv, hvy,
            dotProduct_comm y v, hvy]
          simp [sq]
        have e2 : nsq (T *ᵥ x) = a ^ 2 * ν + nsq (T *ᵥ y) := by
          have hyv : y ⬝ᵥ (gram T *ᵥ v) = 0 := by
            rw [hev, dotProduct_smul, dotProduct_comm, hvy, smul_zero]
          have hvy2 : v ⬝ᵥ (gram T *ᵥ y) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              show (gram T)ᵀ = gram T by simp [gram, Matrix.transpose_mul], dotProduct_comm, hyv]
          have hvv2 : v ⬝ᵥ (gram T *ᵥ v) = ν := by rw [hev, dotProduct_smul, hvv]; simp
          rw [nsq_mulVec, nsq_mulVec, hx, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
            dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
            dotProduct_smul, hvv2, hvy2, hyv]
          simp only [smul_eq_mul]
          ring
        have e3 := nsq_mulVec_le T y
        rw [quad, e2, e1, ← ha]
        rw [hnorm] at e3 ⊢
        nlinarith [mul_le_mul_of_nonneg_right hν (sq_nonneg a)]
      rw [← hnorm, ← hnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · have h1 : ‖T‖ ≤ ‖T'‖ := by
        refine opNorm_le (norm_nonneg _) fun x => le_trans ?_ (nsq_mulVec_le T' x)
        rw [quad]
        have := mul_nonneg hb.le (sq_nonneg (v ⬝ᵥ x))
        linarith
      rw [← hnorm, ← hnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [reff, reff, htop, hT', Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, hvv,
    smul_eq_mul, mul_one, add_div]

end JepaIsotropy

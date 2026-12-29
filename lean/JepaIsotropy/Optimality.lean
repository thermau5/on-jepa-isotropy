import JepaIsotropy.Defs

/-!
# Theorem 4.2: optimality of predictive isotropy

At fixed trace `τ` and rank at most `d`, the isotropic spectrum is the unique minimizer of
both excess-risk guarantees.
-/

namespace JepaIsotropy

open Matrix Finset

variable {m p d K : ℕ} {τ ρ : ℝ} {T : Matrix (Fin m) (Fin p) ℝ}

/-- `λ₁(H_K) ≥ τ / d`. -/
lemma div_le_lam_zero (hd : 0 < d) (hdp : d ≤ p) (hr : T.rank ≤ d)
    (ht : (gram T).trace = τ) : τ / d ≤ lam T 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd', ← ht, ← sum_lam_eq_of_rank_le hdp hr]
  calc ∑ i ∈ range d, lam T i ≤ ∑ _i ∈ range d, lam T 0 :=
        Finset.sum_le_sum fun i _ => lam_antitone T (Nat.zero_le i)
    _ = lam T 0 * d := by simp [mul_comm]

/-- `λ₁(H_K) = τ / d` holds exactly at the isotropic spectrum. -/
lemma lam_zero_eq_iff (hd : 0 < d) (hdp : d ≤ p) (hr : T.rank ≤ d)
    (ht : (gram T).trace = τ) : lam T 0 = τ / d ↔ IsotropicSpectrum d τ T := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun h => ?_, fun h => h 0 hd⟩
  have hle : ∀ i ∈ range d, lam T i ≤ τ / d := fun i _ => h ▸ lam_antitone T (Nat.zero_le i)
  have hsum : ∑ i ∈ range d, lam T i = ∑ _i ∈ range d, τ / d := by
    rw [sum_lam_eq_of_rank_le hdp hr, ht]
    simp [mul_div_cancel₀ _ hd']
  intro i hi
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum i (by simpa using hi)

/-- For `rank T_K ≤ d` the relative gap is at most one. -/
lemma relGap_le_one (T : Matrix (Fin m) (Fin p) ℝ) : relGap d T ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  have h1 : sing T (d - 1) ≤ sing T 0 :=
    Real.sqrt_le_sqrt (lam_antitone T (Nat.zero_le _))
  have h2 : 0 ≤ sing T d := Real.sqrt_nonneg _
  linarith

/-- The isotropic spectrum has relative gap one. -/
lemma relGap_eq_one (hd : 0 < d) (hτ : 0 < τ) (hr : T.rank ≤ d)
    (h : IsotropicSpectrum d τ T) : relGap d T = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < sing T 0 := by
    rw [sing, h 0 hd]
    exact Real.sqrt_pos.2 (div_pos hτ hd')
  have h1 : sing T (d - 1) = sing T 0 := by
    rw [sing, sing, h (d - 1) (by omega), h 0 hd]
  have h2 : sing T d = 0 := by rw [sing, lam_eq_zero_of_rank_le hr le_rfl, Real.sqrt_zero]
  rw [relGap, h1, h2, sub_zero, div_self h0.ne']

/-- **Theorem 4.2, first bullet.** Over all `T_K` with `rank T_K ≤ d` and `Tr H_K = τ`, the
guarantee of Proposition 3.12 is at least `5 τ ρ² / K`, with equality exactly at the isotropic
spectrum. -/
theorem postSaturation_optimal (hd : 0 < d) (hdp : d ≤ p) (hK : 0 < K) (hρ : 0 < ρ)
    (hr : T.rank ≤ d) (ht : (gram T).trace = τ) :
    5 * τ * ρ ^ 2 / K ≤ postSaturationGuarantee d K ρ T ∧
      (postSaturationGuarantee d K ρ T = 5 * τ * ρ ^ 2 / K ↔ IsotropicSpectrum d τ T) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < 5 * d / K * ρ ^ 2 := by positivity
  have e1 : postSaturationGuarantee d K ρ T = 5 * d / K * ρ ^ 2 * lam T 0 := by
    rw [postSaturationGuarantee]; ring
  have e2 : 5 * τ * ρ ^ 2 / K = 5 * d / K * ρ ^ 2 * (τ / d) := by field_simp
  rw [e1, e2, ← lam_zero_eq_iff hd hdp hr ht]
  exact ⟨mul_le_mul_of_nonneg_left (div_le_lam_zero hd hdp hr ht) hc.le,
    mul_right_inj' hc.ne'⟩

/-- **Theorem 4.2, second bullet.** Among those `T_K` whose relative gap exceeds `ρ`, the
guarantee of the oracle inequality is at least `3 τ ρ² / (K (1 - ρ)²)`, with equality exactly
at the isotropic spectrum. -/
theorem oracle_optimal (hd : 0 < d) (hdp : d ≤ p) (hK : 0 < K) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hr : T.rank ≤ d) (ht : (gram T).trace = τ) (hgap : ρ < relGap d T) :
    3 * τ * ρ ^ 2 / (K * (1 - ρ) ^ 2) ≤ oracleGuarantee d K ρ T ∧
      (oracleGuarantee d K ρ T = 3 * τ * ρ ^ 2 / (K * (1 - ρ) ^ 2) ↔
        IsotropicSpectrum d τ T) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hg1 : relGap d T ≤ 1 := relGap_le_one T
  have hg0 : 0 < relGap d T - ρ := by linarith
  have h1 : 0 < 1 - ρ := by linarith
  have hlam := div_le_lam_zero hd hdp hr ht
  have hlam0 : 0 < lam T 0 := lt_of_lt_of_le (div_pos hτ hd') hlam
  have e2 : 3 * τ * ρ ^ 2 / (K * (1 - ρ) ^ 2) = 3 * d / K * (ρ / (1 - ρ)) ^ 2 * (τ / d) := by
    field_simp
  have hc : 0 < 3 * d / K * (ρ / (1 - ρ)) ^ 2 := by positivity
  -- replacing the relative gap by one lowers the guarantee
  have step1 : 3 * d / K * (ρ / (1 - ρ)) ^ 2 * lam T 0 ≤ oracleGuarantee d K ρ T := by
    have hfrac : ρ / (1 - ρ) ≤ ρ / (relGap d T - ρ) :=
      div_le_div_of_nonneg_left hρ.le hg0 (by linarith)
    have hsq : (ρ / (1 - ρ)) ^ 2 ≤ (ρ / (relGap d T - ρ)) ^ 2 :=
      pow_le_pow_left₀ (div_pos hρ h1).le hfrac 2
    have hcoef : 0 ≤ 3 * d * lam T 0 / K := by positivity
    calc 3 * d / K * (ρ / (1 - ρ)) ^ 2 * lam T 0
        = 3 * d * lam T 0 / K * (ρ / (1 - ρ)) ^ 2 := by ring
      _ ≤ oracleGuarantee d K ρ T := mul_le_mul_of_nonneg_left hsq hcoef
  have step2 : 3 * d / K * (ρ / (1 - ρ)) ^ 2 * (τ / d) ≤
      3 * d / K * (ρ / (1 - ρ)) ^ 2 * lam T 0 := mul_le_mul_of_nonneg_left hlam hc.le
  rw [e2]
  refine ⟨step2.trans step1, fun h => ?_, fun h => ?_⟩
  · rw [← lam_zero_eq_iff hd hdp hr ht]
    exact mul_left_cancel₀ hc.ne' (le_antisymm (step1.trans h.le) step2)
  · rw [oracleGuarantee, relGap_eq_one hd hτ hr h, h 0 hd]
    ring

/-- The isotropic spectrum is attained, so both lower bounds above are minima.  For `ρ < 1` the
operator also satisfies the constraint `ρ < relGap d T` of the second bullet. -/
theorem exists_isotropic (hd : 0 < d) (hdm : d ≤ m) (hdp : d ≤ p) (hτ : 0 < τ) :
    ∃ T : Matrix (Fin m) (Fin p) ℝ, T.rank ≤ d ∧ (gram T).trace = τ ∧
      IsotropicSpectrum d τ T ∧ relGap d T = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 ≤ τ / d := (div_pos hτ hd').le
  let w : Fin p → ℝ := fun j => if (j : ℕ) < d then τ / d else 0
  let T : Matrix (Fin m) (Fin p) ℝ :=
    Matrix.of fun i j => if (i : ℕ) = j ∧ (j : ℕ) < d then √(τ / d) else 0
  have hgram : gram T = Matrix.diagonal w := by
    ext j k
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply,
      Matrix.diagonal_apply, w]
    by_cases hj : (j : ℕ) < d
    · rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin m)]
      · by_cases hjk : j = k
        · subst hjk
          simp only [hj, and_self, ite_true]
          exact Real.mul_self_sqrt hq
        · have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
          simp [hjk, this]
      · intro i _ hi
        have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
        simp [this]
      · simp
    · simp [hj]
  have hcard : ∑ j : Fin p, w j = τ := by
    have : ∑ j : Fin p, w j = ∑ j ∈ range p, if j < d then τ / d else 0 :=
      (Finset.sum_range (fun j => if j < d then τ / d else 0)).symm
    rw [this, ← Finset.sum_subset (Finset.range_subset_range.2 hdp)]
    · rw [Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)]
      simp [mul_div_cancel₀ _ hd'.ne']
    · intro j _ hj
      exact ite_eq_right (by simpa using hj)
  have htr : (gram T).trace = τ := by
    rw [hgram, Matrix.trace_diagonal, hcard]
  have hrank : T.rank ≤ d := by
    rw [← Matrix.rank_transpose_mul_self, ← gram, hgram, Matrix.rank_diagonal]
    refine (Fintype.card_le_of_injective
      (fun j : {j // w j ≠ 0} => (⟨j.1, ?_⟩ : Fin d)) ?_).trans (Fintype.card_fin d).le
    · by_contra h
      exact j.2 (ite_eq_right h)
    · intro a b hab
      exact Subtype.ext (Fin.ext (by simpa using hab))
  have hle : lam T 0 ≤ τ / d := by
    obtain ⟨e, he⟩ := lam_eq_eigenvalues T
    have hp : 0 < p := by omega
    rw [show (0 : ℕ) = ((⟨0, hp⟩ : Fin p) : ℕ) from rfl, he]
    set i := e ⟨0, hp⟩
    set v := (gram_isHermitian T).eigenvectorBasis i
    have hv : v ≠ 0 := (gram_isHermitian T).eigenvectorBasis.orthonormal.ne_zero i
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (by ext j; simpa using h j)
    have hmul := congrFun ((gram_isHermitian T).mulVec_eigenvectorBasis i) j
    have hmul' : w j * v j = (gram_isHermitian T).eigenvalues i * v j := by
      have h2 : (gram T *ᵥ (v : Fin p → ℝ)) j = w j * v j := by
        rw [hgram, Matrix.mulVec_diagonal]
      rw [← h2]
      simpa using hmul
    rw [← mul_right_cancel₀ hj hmul']
    simp only [w]
    split_ifs
    · exact le_rfl
    · exact hq
  have hiso : IsotropicSpectrum d τ T :=
    (lam_zero_eq_iff hd hdp hrank htr).1 (le_antisymm hle (div_le_lam_zero hd hdp hrank htr))
  exact ⟨T, hrank, htr, hiso, relGap_eq_one hd hτ hrank hiso⟩

end JepaIsotropy

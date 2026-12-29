import Mathlib

/-!
# Definitions

`T : Matrix (Fin m) (Fin p) ℝ` is the whitened end-to-end map `T_K`, with `m = K d` and
`p = D_x`.  Eigenvalues are indexed from `0`, so `lam T 0` is `λ₁(H_K)` in the paper.
-/

namespace JepaIsotropy

open Matrix Finset

variable {m p : ℕ}

/-- The Gram matrix `H_K = T_Kᵀ T_K`. -/
def gram (T : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := Tᵀ * T

lemma gram_posSemidef (T : Matrix (Fin m) (Fin p) ℝ) : (gram T).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self T
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma gram_isHermitian (T : Matrix (Fin m) (Fin p) ℝ) : (gram T).IsHermitian :=
  (gram_posSemidef T).1

/-- The eigenvalues of `H_K` in decreasing order, and `0` beyond the dimension `p`. -/
noncomputable def lam (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : ℝ :=
  if h : i < p then
    (gram_isHermitian T).eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm ⟨i, h⟩)
  else 0

/-- The singular values of `T_K` in decreasing order. -/
noncomputable def sing (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : ℝ := √(lam T i)

/-- The relative gap `(σ_d(T_K) - σ_{d+1}(T_K)) / σ₁(T_K)` at rank `d`. -/
noncomputable def relGap (d : ℕ) (T : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  (sing T (d - 1) - sing T d) / sing T 0

/-- The excess-risk guarantee of Proposition 3.12: `(5 d λ₁(H_K) / K) ρ²`. -/
noncomputable def postSaturationGuarantee (d K : ℕ) (ρ : ℝ)
    (T : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  5 * d * lam T 0 / K * ρ ^ 2

/-- The excess-risk guarantee of the oracle inequality (Theorem 3.16) at `r = d`:
`(3 d λ₁(H_K) / K) (ρ / (gap - ρ))²`. -/
noncomputable def oracleGuarantee (d K : ℕ) (ρ : ℝ)
    (T : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  3 * d * lam T 0 / K * (ρ / (relGap d T - ρ)) ^ 2

/-- Predictive isotropy at trace `τ`: `λ₁(H_K) = ⋯ = λ_d(H_K) = τ / d`. -/
def IsotropicSpectrum (d : ℕ) (τ : ℝ) (T : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ i < d, lam T i = τ / d

/-! ### The spectrum of `H_K` -/

/-- Every ordered eigenvalue is an eigenvalue in Mathlib's unordered indexing. -/
lemma lam_eq_eigenvalues (T : Matrix (Fin m) (Fin p) ℝ) :
    ∃ e : Fin p ≃ Fin p, ∀ i : Fin p, lam T i = (gram_isHermitian T).eigenvalues (e i) := by
  refine ⟨(finCongr (Fintype.card_fin p).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _)), fun i => ?_⟩
  simp [lam, Matrix.IsHermitian.eigenvalues, i.2, finCongr]

lemma lam_nonneg (T : Matrix (Fin m) (Fin p) ℝ) (i : ℕ) : 0 ≤ lam T i := by
  by_cases h : i < p
  · obtain ⟨e, he⟩ := lam_eq_eigenvalues T
    rw [show i = ((⟨i, h⟩ : Fin p) : ℕ) from rfl, he]
    exact (gram_posSemidef T).eigenvalues_nonneg _
  · simp [lam, h]

lemma lam_antitone (T : Matrix (Fin m) (Fin p) ℝ) : Antitone (lam T) := by
  intro i j hij
  by_cases hj : j < p
  · have hi : i < p := lt_of_le_of_lt hij hj
    simp only [lam, hi, hj, dite_eq_left]
    exact (gram_isHermitian T).eigenvalues₀_antitone (by simpa [Fin.le_def] using hij)
  · have : lam T j = 0 := by simp [lam, hj]
    rw [this]
    exact lam_nonneg T i

lemma sum_lam_eq_trace (T : Matrix (Fin m) (Fin p) ℝ) :
    ∑ i ∈ range p, lam T i = (gram T).trace := by
  obtain ⟨e, he⟩ := lam_eq_eigenvalues T
  rw [Finset.sum_range, (gram_isHermitian T).trace_eq_sum_eigenvalues]
  simp only [he]
  simpa using Equiv.sum_comp e (fun i => (gram_isHermitian T).eigenvalues i)

/-- If `rank T_K ≤ d`, the eigenvalues past the first `d` vanish. -/
lemma lam_eq_zero_of_rank_le {d : ℕ} {T : Matrix (Fin m) (Fin p) ℝ} (hr : T.rank ≤ d)
    {i : ℕ} (hi : d ≤ i) : lam T i = 0 := by
  by_contra hne
  have hip : i < p := by
    by_contra h
    exact hne (by simp [lam, h])
  obtain ⟨e, he⟩ := lam_eq_eigenvalues T
  have hpos : 0 < lam T i := lt_of_le_of_ne (lam_nonneg T i) (Ne.symm hne)
  have hrank : (gram T).rank ≤ d := by
    rw [gram, Matrix.rank_transpose_mul_self]
    exact hr
  rw [(gram_isHermitian T).rank_eq_card_non_zero_eigs] at hrank
  have hinj : Fintype.card (Fin (i + 1)) ≤
      Fintype.card {j // (gram_isHermitian T).eigenvalues j ≠ 0} := by
    refine Fintype.card_le_of_injective
      (fun j => ⟨e ⟨j, by omega⟩, ?_⟩) ?_
    · rw [← he]
      exact (lt_of_lt_of_le hpos (lam_antitone T (by simp; omega))).ne'
    · intro a b hab
      simpa [Fin.ext_iff] using hab
  rw [Fintype.card_fin] at hinj
  omega

lemma sum_lam_eq_of_rank_le {d : ℕ} {T : Matrix (Fin m) (Fin p) ℝ} (hd : d ≤ p)
    (hr : T.rank ≤ d) : ∑ i ∈ range d, lam T i = (gram T).trace := by
  rw [← sum_lam_eq_trace]
  refine Finset.sum_subset (by simpa using hd) fun i _ hi => ?_
  exact lam_eq_zero_of_rank_le hr (by simpa using hi)

end JepaIsotropy

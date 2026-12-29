import JepaIsotropy.Spectral

/-!
# JEPA as reduced-rank regression

`mse μ Y Z B` is `E ‖Y - B Z‖²` under the measure `μ`, and `risk K μ Y Z B` divides it by `K`.
The empirical risk is the same definition under the empirical measure (`empirical_risk_eq`), so
the results below cover both the population solution and the ERM.

`R` is any invertible matrix with `R Rᵀ = Σ_ZZ`.  The paper uses the symmetric root `Σ_ZZ^{1/2}`.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory

variable {m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y : Ω → Fin m → ℝ} {Z : Ω → Fin p → ℝ}

/-- The second moment `E[U Wᵀ]`. -/
noncomputable def moment {a b : ℕ} (μ : Measure Ω) (U : Ω → Fin a → ℝ) (W : Ω → Fin b → ℝ) :
    Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j => ∫ ω, U ω i * W ω j ∂μ

/-- `E ‖Y - B Z‖²`. -/
noncomputable def mse (μ : Measure Ω) (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : ℝ := ∫ ω, ∑ i, (Y ω i - (B *ᵥ Z ω) i) ^ 2 ∂μ

/-- JEPA's risk `R_K(B)`. -/
noncomputable def risk (K : ℕ) (μ : Measure Ω) (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : ℝ := mse μ Y Z B / K

/-- The whitened OLS solution `T = Σ_YZ R⁻ᵀ`. -/
noncomputable def whitenedOLS (μ : Measure Ω) (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ := moment μ Y Z * (Rᵀ)⁻¹

/-- The unconstrained OLS map `Σ_YZ Σ_ZZ⁻¹`. -/
noncomputable def ols (μ : Measure Ω) (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ) :
    Matrix (Fin m) (Fin p) ℝ := moment μ Y Z * (moment μ Z Z)⁻¹

private lemma integral_sum₂ {a b : ℕ} (c : Fin a → Fin b → ℝ) (f : Fin a → Fin b → Ω → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    ∫ ω, ∑ i, ∑ j, c i j * f i j ω ∂μ = ∑ i, ∑ j, c i j * ∫ ω, f i j ω ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hf i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hf i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma mse_expand (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (B : Matrix (Fin m) (Fin p) ℝ) :
    mse μ Y Z B = (∫ ω, ∑ i, Y ω i ^ 2 ∂μ) - 2 * (B * (moment μ Y Z)ᵀ).trace
      + (B * moment μ Z Z * Bᵀ).trace := by
  have hYZ : ∀ i j, Integrable (fun ω => Y ω i * Z ω j) μ := fun i j =>
    (hY i).integrable_mul (hZ j)
  have hZZ : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ := fun i j =>
    (hZ i).integrable_mul (hZ j)
  have hYY : ∀ i, Integrable (fun ω => Y ω i ^ 2) μ := fun i => (hY i).integrable_sq
  have hpt : ∀ ω, ∑ i, (Y ω i - (B *ᵥ Z ω) i) ^ 2
      = (∑ i, Y ω i ^ 2) - 2 * (∑ i, ∑ j, B i j * (Y ω i * Z ω j))
        + ∑ i, ∑ k, ∑ j, B i j * B i k * (Z ω j * Z ω k) := by
    intro ω
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ j, B i j * (Y ω i * Z ω j) = Y ω i * (B *ᵥ Z ω) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ k, ∑ j, B i j * B i k * (Z ω j * Z ω k) = (B *ᵥ Z ω) i * (B *ᵥ Z ω) i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2]
    ring
  have hi1 : Integrable (fun ω => ∑ i, Y ω i ^ 2) μ := integrable_finsetSum _ fun i _ => hYY i
  have hi2 : Integrable (fun ω => ∑ i, ∑ j, B i j * (Y ω i * Z ω j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hYZ i j).const_mul _
  have hi3 : Integrable (fun ω => ∑ i, ∑ k, ∑ j, B i j * B i k * (Z ω j * Z ω k)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => (hZZ j k).const_mul _
  have e2 : ∫ ω, ∑ i, ∑ j, B i j * (Y ω i * Z ω j) ∂μ = (B * (moment μ Y Z)ᵀ).trace := by
    refine (integral_sum₂ (fun i j => B i j) (fun i j ω => Y ω i * Z ω j) hYZ).trans ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, moment,
      Matrix.of_apply]
  have e3 : ∫ ω, ∑ i, ∑ k, ∑ j, B i j * B i k * (Z ω j * Z ω k) ∂μ
      = (B * moment μ Z Z * Bᵀ).trace := by
    refine (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => (hZZ j k).const_mul (B i j * B i k)).trans ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, moment,
      Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (integral_sum₂ (fun k j => B i j * B i k) (fun k j ω => Z ω j * Z ω k)
      fun k j => hZZ j k).trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hi4 : Integrable (fun ω => 2 * ∑ i, ∑ j, B i j * (Y ω i * Z ω j)) μ := hi2.const_mul 2
  have hi5 : Integrable (fun ω => (∑ i, Y ω i ^ 2) - 2 * ∑ i, ∑ j, B i j * (Y ω i * Z ω j)) μ :=
    hi1.sub hi4
  unfold mse
  simp only [hpt]
  rw [integral_add hi5 hi3, integral_sub hi1 hi4, integral_const_mul, e2, e3]

section Whitening

variable {R : Matrix (Fin p) (Fin p) ℝ}

lemma ols_mul_root (hR : IsUnit R.det) (hRR : R * Rᵀ = moment μ Z Z) :
    ols μ Y Z * R = whitenedOLS μ Y Z R := by
  rw [ols, whitenedOLS, ← hRR, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]

/-- **Risk identity**, the display (eq:pf_risk_identity) in the paper:
`E ‖Y - B Z‖² = E ‖Y - B_OLS Z‖² + ‖B R - T‖_F²`. -/
theorem mse_eq (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (hR : IsUnit R.det) (hRR : R * Rᵀ = moment μ Z Z) (B : Matrix (Fin m) (Fin p) ℝ) :
    mse μ Y Z B = mse μ Y Z (ols μ Y Z) + frobSq (B * R - whitenedOLS μ Y Z R) := by
  set T := whitenedOLS μ Y Z R with hT
  have hRt : IsUnit (Rᵀ).det := by rwa [Matrix.det_transpose]
  have hTR : T * Rᵀ = moment μ Y Z := by
    rw [hT, whitenedOLS, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRt, Matrix.mul_one]
  have key : ∀ C : Matrix (Fin m) (Fin p) ℝ, mse μ Y Z C
      = (∫ ω, ∑ i, Y ω i ^ 2 ∂μ) - frobSq T + frobSq (C * R - T) := by
    intro C
    have h1 : frobSq (C * R - T) = ((C * R - T) * (C * R - T)ᵀ).trace := by
      rw [← frobSq_transpose, frobSq_eq_trace, Matrix.transpose_transpose]
    have h2 : frobSq T = (T * Tᵀ).trace := by
      rw [← frobSq_transpose, frobSq_eq_trace, Matrix.transpose_transpose]
    have h3 : (C * R - T) * (C * R - T)ᵀ
        = C * moment μ Z Z * Cᵀ - C * (moment μ Y Z)ᵀ - (C * (moment μ Y Z)ᵀ)ᵀ + T * Tᵀ := by
      rw [← hRR, ← hTR]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [mse_expand hY hZ, h1, h2, h3, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_transpose]
    ring
  rw [key B, key (ols μ Y Z), ols_mul_root hR hRR, sub_self]
  simp [frobSq]

/-- The closed form `[T]_r R⁻¹` of Proposition 3.1. -/
noncomputable def rrr (T : Matrix (Fin m) (Fin p) ℝ) (V R : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin p) ℝ := trunc T V r * R⁻¹

lemma rank_rrr_le (T : Matrix (Fin m) (Fin p) ℝ) (V R : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) :
    (rrr T V R r).rank ≤ r := (Matrix.rank_mul_le_left _ _).trans (rank_trunc_le T V r)

lemma rrr_mul_root (hR : IsUnit R.det) (T : Matrix (Fin m) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : rrr T V R r * R = trunc T V r := by
  rw [rrr, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]

/-- **Proposition 3.9 (capacity decomposition), attained by the closed form.** -/
theorem mse_rrr (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (hR : IsUnit R.det) (hRR : R * Rᵀ = moment μ Z Z) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : IsRightSVD (whitenedOLS μ Y Z R) V) (r : ℕ) :
    mse μ Y Z (rrr (whitenedOLS μ Y Z R) V R r)
      = mse μ Y Z (ols μ Y Z) + tail (whitenedOLS μ Y Z R) r := by
  rw [mse_eq hY hZ hR hRR, rrr_mul_root hR, eckartYoung_eq hV]

/-- **Proposition 3.9 (capacity decomposition).** The least value of `E ‖Y - B Z‖²` over
`rank B ≤ r` is `E ‖Y - B_OLS Z‖² + ∑_{j > r} σ_j(T)²`. -/
theorem capacity_decomposition (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hR : IsUnit R.det)
    (hRR : R * Rᵀ = moment μ Z Z) (r : ℕ) :
    IsLeast (mse μ Y Z '' {B | B.rank ≤ r})
      (mse μ Y Z (ols μ Y Z) + tail (whitenedOLS μ Y Z R) r) := by
  obtain ⟨V, hV⟩ := exists_isRightSVD (whitenedOLS μ Y Z R)
  refine ⟨⟨_, rank_rrr_le _ V R r, mse_rrr hY hZ hR hRR hV r⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [mse_eq hY hZ hR hRR B]
  have := eckartYoung_le (T := whitenedOLS μ Y Z R)
    ((Matrix.rank_mul_le_left B R).trans hB)
  linarith

/-- **Proposition 3.1 (JEPA as reduced-rank regression).** `[T]_r R⁻¹` minimizes the risk over
maps of rank at most `r`. -/
theorem rrr_isMinOn (K : ℕ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (hR : IsUnit R.det)
    (hRR : R * Rᵀ = moment μ Z Z) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : IsRightSVD (whitenedOLS μ Y Z R) V) (r : ℕ) :
    IsMinOn (risk K μ Y Z) {B | B.rank ≤ r} (rrr (whitenedOLS μ Y Z R) V R r) := by
  intro B hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine div_le_div_of_nonneg_right ?_ hK
  rw [mse_rrr hY hZ hR hRR hV]
  exact (capacity_decomposition hY hZ hR hRR r).2 ⟨B, hB, rfl⟩

end Whitening

/-! ### The empirical risk -/

/-- The empirical measure on `n` samples, indexed by `Fin n`. -/
noncomputable def empirical (n : ℕ) : Measure (Fin n) := (n : ENNReal)⁻¹ • Measure.count

lemma integral_empirical {n : ℕ} (f : Fin n → ℝ) :
    ∫ i, f i ∂(empirical n) = (∑ i, f i) / n := by
  rw [empirical, integral_smul_measure, integral_count]
  simp [div_eq_inv_mul]

lemma memLp_empirical {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : MemLp f 2 (empirical n) := by
  have : IsFiniteMeasure (empirical n) := by
    refine ⟨?_⟩
    rw [empirical, smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hn)) ?_
    simp
  exact MemLp.of_discrete

/-- Under the empirical measure, `risk` is `(nK)⁻¹ ∑ᵢ ‖Yᵢ - B Zᵢ‖²`. -/
theorem empirical_risk_eq {n : ℕ} (K : ℕ) (Y : Fin n → Fin m → ℝ) (Z : Fin n → Fin p → ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) :
    risk K (empirical n) Y Z B
      = (∑ i, ∑ k, (Y i k - (B *ᵥ Z i) k) ^ 2) / (n * K) := by
  rw [risk, mse, integral_empirical, div_div]

/-- **Proposition 3.1 for the ERM.** The closed form with sample moments minimizes the empirical
risk over maps of rank at most `r`. -/
theorem erm_isMinOn {n : ℕ} (hn : 0 < n) (K : ℕ) (Y : Fin n → Fin m → ℝ)
    (Z : Fin n → Fin p → ℝ) {R V : Matrix (Fin p) (Fin p) ℝ} (hR : IsUnit R.det)
    (hRR : R * Rᵀ = moment (empirical n) Z Z)
    (hV : IsRightSVD (whitenedOLS (empirical n) Y Z R) V) (r : ℕ) :
    IsMinOn (risk K (empirical n) Y Z) {B | B.rank ≤ r}
      (rrr (whitenedOLS (empirical n) Y Z R) V R r) :=
  rrr_isMinOn K (fun _ => memLp_empirical hn _) (fun _ => memLp_empirical hn _) hR hRR hV r

end JepaIsotropy

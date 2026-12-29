import JepaIsotropy.WeightedJets

/-!
# The weighted loss to fifth order (Lemma C.1, Part 2)

The square `‖(E - M) R‖_F²` minus its terms of degree two to five in `H` is `O(‖R‖² ‖H‖_F⁶)`.
-/

namespace JepaIsotropy

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- The terms of degree two to five of `‖a₁ + a₂ + a₃ + a₄‖²`. -/
noncomputable def low {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a1 a2 a3 a4 : V) : ℝ :=
  ‖a1‖ ^ 2 + 2 * ⟪a1, a2⟫ + (‖a2‖ ^ 2 + 2 * ⟪a1, a3⟫) + (2 * ⟪a1, a4⟫ + 2 * ⟪a2, a3⟫)

section abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma inner_order {x y : V} {A B r h : ℝ} {i j : ℕ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hx : ‖x‖ ≤ A * r * h ^ i) (hy : ‖y‖ ≤ B * r * h ^ j)
    (hij : 6 ≤ i + j) : |⟪x, y⟫| ≤ A * B * (r ^ 2 * h ^ 6) := by
  have h2 : h ^ (i + j) ≤ h ^ 6 := pow_le_pow_of_le_one h0 h1 hij
  calc |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ (A * r * h ^ i) * (B * r * h ^ j) :=
        mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = A * B * (r ^ 2 * h ^ (i + j)) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

lemma inner_large {x y : V} {A B r h : ℝ} {i j : ℕ} (h1 : 1 / 4 < h)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hx : ‖x‖ ≤ A * r * h ^ i) (hy : ‖y‖ ≤ B * r * h ^ j)
    (hij : i + j ≤ 6) : |⟪x, y⟫| ≤ 4 ^ 6 * (A * B * (r ^ 2 * h ^ 6)) := by
  have h2 : h ^ (i + j) ≤ 4 ^ 6 * h ^ 6 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
    have h3 : (1 : ℝ) ≤ (4 * h) ^ k := one_le_pow₀ (by linarith)
    have h4 : (4 : ℝ) ^ k ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc h ^ (i + j) = h ^ (i + j) * 1 := (mul_one _).symm
      _ ≤ h ^ (i + j) * (4 * h) ^ k := by gcongr
      _ = 4 ^ k * h ^ 6 := by rw [mul_pow, hk, pow_add h (i + j) k]; ring
      _ ≤ _ := by gcongr
  calc |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ (A * r * h ^ i) * (B * r * h ^ j) :=
        mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = A * B * r ^ 2 * h ^ (i + j) := by rw [pow_add]; ring
    _ ≤ A * B * r ^ 2 * (4 ^ 6 * h ^ 6) := by gcongr
    _ = _ := by ring

/-- The remainder of the square. -/
lemma low_bound {a1 a2 a3 a4 y : V} {C D r h : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (h0 : 0 ≤ h) (b1 : ‖a1‖ ≤ C * r * h ^ 1) (b2 : ‖a2‖ ≤ C * r * h ^ 2)
    (b3 : ‖a3‖ ≤ C * r * h ^ 3) (b4 : ‖a4‖ ≤ C * r * h ^ 4) (by_ : ‖y‖ ≤ 2 * r * h ^ 1)
    (hs : h ≤ 1 / 4 → ‖y - a1 - a2 - a3 - a4‖ ≤ D * r * h ^ 5) :
    |‖y‖ ^ 2 - low a1 a2 a3 a4|
      ≤ (4 ^ 6 * (4 + 10 * C ^ 2) + 6 * C ^ 2 + 8 * (C * D) + D ^ 2) * (r ^ 2 * h ^ 6) := by
  have hz : 0 ≤ r ^ 2 * h ^ 6 := by positivity
  have hCC : 0 ≤ C * C := by positivity
  have hCD : 0 ≤ C * D := by positivity
  have hDD : 0 ≤ D * D := by positivity
  by_cases hh : h ≤ 1 / 4
  · have h1 : h ≤ 1 := by linarith
    have br := hs hh
    set ρ := y - a1 - a2 - a3 - a4 with hρ
    have ey : y = a1 + a2 + a3 + a4 + ρ := by rw [hρ]; abel
    have e : ‖y‖ ^ 2 - low a1 a2 a3 a4 = 2 * ⟪a2, a4⟫ + ⟪a3, a3⟫ + 2 * ⟪a3, a4⟫ + ⟪a4, a4⟫
        + 2 * ⟪a1, ρ⟫ + 2 * ⟪a2, ρ⟫ + 2 * ⟪a3, ρ⟫ + 2 * ⟪a4, ρ⟫ + ⟪ρ, ρ⟫ := by
      rw [ey, low]
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right]
      rw [real_inner_comm a1 a2, real_inner_comm a1 a3, real_inner_comm a1 a4,
        real_inner_comm a1 ρ, real_inner_comm a2 a3, real_inner_comm a2 a4, real_inner_comm a2 ρ,
        real_inner_comm a3 a4, real_inner_comm a3 ρ, real_inner_comm a4 ρ]
      ring
    have t1 := inner_order h0 h1 hC hC b2 b4 (by norm_num)
    have t2 := inner_order h0 h1 hC hC b3 b3 (by norm_num)
    have t3 := inner_order h0 h1 hC hC b3 b4 (by norm_num)
    have t4 := inner_order h0 h1 hC hC b4 b4 (by norm_num)
    have t5 := inner_order h0 h1 hD hC b1 br (by norm_num)
    have t6 := inner_order h0 h1 hD hC b2 br (by norm_num)
    have t7 := inner_order h0 h1 hD hC b3 br (by norm_num)
    have t8 := inner_order h0 h1 hD hC b4 br (by norm_num)
    have t9 := inner_order h0 h1 hD hD br br (by norm_num)
    have hCz := mul_nonneg hCC hz
    rw [e]
    rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 t9 ⊢
    constructor <;> nlinarith
  · push Not at hh
    have t0 := inner_large hh zero_le_two zero_le_two by_ by_ (by norm_num)
    have t1 := inner_large hh hC hC b1 b1 (by norm_num)
    have t2 := inner_large hh hC hC b1 b2 (by norm_num)
    have t3 := inner_large hh hC hC b2 b2 (by norm_num)
    have t4 := inner_large hh hC hC b1 b3 (by norm_num)
    have t5 := inner_large hh hC hC b1 b4 (by norm_num)
    have t6 := inner_large hh hC hC b2 b3 (by norm_num)
    have hCz := mul_nonneg hCC hz
    have hCDz := mul_nonneg hCD hz
    have hDz := mul_nonneg hDD hz
    rw [low]
    simp only [← real_inner_self_eq_norm_sq]
    rw [abs_le] at t0 t1 t2 t3 t4 t5 t6 ⊢
    constructor <;> nlinarith

end abstract

variable {m p d : ℕ}

/-- `A ↦ A R` into the Euclidean space. -/
noncomputable def wr (R : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin m) (Fin p) ℝ) : Vec m p :=
  ofM (A * R)

lemma norm_wr_le (R : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin m) (Fin p) ℝ) :
    ‖wr R A‖ ≤ fn A * ‖R‖ := fn_mul_right A R

/-- The terms of degree two to five of the weighted loss. -/
noncomputable def lowLoss (R : Matrix (Fin p) (Fin p) ℝ) (K : Matrix (Fin p) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  low (wr R (tang Pu Pv H)) (wr R (quad K Pu Pv H)) (wr R (cubic K Pu Pv H))
    (wr R (quartic K Pu Pv H))

/-- The remainder of the weighted loss, for `‖M†‖ ≤ 1` and every `H`. -/
theorem loss_bound (m p d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (M : Matrix (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ) (Pv : Matrix (Fin p) (Fin p) ℝ)
    (H E : Matrix (Fin m) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ), PInv d M K Pu Pv 1 →
      Trunc d M E H →
        |‖wr R (E - M)‖ ^ 2 - lowLoss R K Pu Pv H| ≤ C * (‖R‖ ^ 2 * fn H ^ 6) := by
  obtain ⟨C, hC, h1⟩ := jets_le m p
  obtain ⟨D, hD, h2⟩ := expansion_four m p d
  refine ⟨_, by positivity, fun M K Pu Pv H E R hp ht =>
    low_bound (C := C) (D := D) hC hD (norm_nonneg R) (fn_nonneg H) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals obtain ⟨j1, j2, j3, j4⟩ := h1 K Pu Pv H hp.bd hp.pu hp.pv
  · refine (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right j1 (norm_nonneg R)).trans
      (le_of_eq (by ring)))
  · refine (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right j2 (norm_nonneg R)).trans
      (le_of_eq (by ring)))
  · refine (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right j3 (norm_nonneg R)).trans
      (le_of_eq (by ring)))
  · refine (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right j4 (norm_nonneg R)).trans
      (le_of_eq (by ring)))
  · refine (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right ht.err_le (norm_nonneg R)).trans
      (le_of_eq (by ring)))
  · intro hH
    have e : wr R (E - M) - wr R (tang Pu Pv H) - wr R (quad K Pu Pv H) - wr R (cubic K Pu Pv H)
        - wr R (quartic K Pu Pv H)
        = wr R (E - M - tang Pu Pv H - quad K Pu Pv H - cubic K Pu Pv H - quartic K Pu Pv H) := by
      simp only [wr, Matrix.sub_mul]
      rfl
    rw [e]
    exact (norm_wr_le _ _).trans ((mul_le_mul_of_nonneg_right (h2 M K Pu Pv H E hp ht hH)
      (norm_nonneg R)).trans (le_of_eq (by ring)))

end JepaIsotropy

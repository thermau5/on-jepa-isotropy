import JepaIsotropy.InteriorAverage
import JepaIsotropy.InteriorGap
import JepaIsotropy.RiskFormula

/-!
# Lemma C.4: the flat spectrum is the unique minimizer among spectra bounded below

`interior_gap` has the form used by `regimeInputs`, and `interior_flat_optimal` has no inputs.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder NNReal

variable {m p d : ℕ}

/-! ### Symmetry in the coordinates of the spectrum -/

/-- The permutation matrix of `s`. -/
def permM {k : ℕ} (s : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if s i = j then 1 else 0

lemma permM_orth {k : ℕ} (s : Equiv.Perm (Fin k)) : (permM s)ᵀ * permM s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp s.symm]
  simp [permM, Matrix.transpose_apply, eq_comm]

lemma permM_orth' {k : ℕ} (s : Equiv.Perm (Fin k)) : ((permM s)ᵀ)ᵀ * (permM s)ᵀ = 1 := by
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.1 (permM_orth s)

lemma permM_mul (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin p)) (T : Matrix (Fin m) (Fin p) ℝ) :
    permM a * T * (permM b)ᵀ = Matrix.of fun i j => T (a i) (b j) := by
  ext i j
  simp [Matrix.mul_apply, permM]

lemma swap_castLE {k : ℕ} (h : d ≤ k) (i j : Fin d) (a : Fin k) :
    ((Equiv.swap (Fin.castLE h i) (Fin.castLE h j) a : Fin k) : ℕ) = Equiv.swap (i : ℕ) j a := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castLE]
  split_ifs <;> simp

lemma diagT_swap (hdm : d ≤ m) (hdp : d ≤ p) (i j : Fin d) (l : Fin d → ℝ) :
    diagT m p (fun k => l (Equiv.swap i j k))
      = permM (Equiv.swap (Fin.castLE hdm i) (Fin.castLE hdm j)) * diagT m p l
        * (permM (Equiv.swap (Fin.castLE hdp i) (Fin.castLE hdp j)))ᵀ := by
  rw [permM_mul]
  ext a b
  simp only [diagT, Matrix.of_apply, swap_castLE]
  have h1 : (Equiv.swap (i : ℕ) j a = Equiv.swap (i : ℕ) j b) ↔ (a : ℕ) = b :=
    (Equiv.swap (i : ℕ) j).injective.eq_iff
  have h2 : Equiv.swap (i : ℕ) j a < d ↔ (a : ℕ) < d := by
    have := i.2
    have := j.2
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  by_cases h : (a : ℕ) = b ∧ (a : ℕ) < d
  · rw [dite_eq_left h, dite_eq_left ⟨h1.2 h.1, h2.2 h.2⟩]
    congr 2
    have := swap_castLE (le_refl d) i j ⟨a, h.2⟩
    exact Fin.ext (by simpa using this)
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h1.1 h'.1, h2.1 h'.2⟩]

/-- The risk is symmetric in the coordinates of the spectrum. -/
lemma expRisk_swap (hdm : d ≤ m) (hdp : d ≤ p) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) (n : ℕ) {v : ℝ} (hv : 0 < v) (i j : Fin d)
    (l : Fin d → ℝ) :
    expRisk t (diagT m p fun k => l (Equiv.swap i j k)) n v = expRisk t (diagT m p l) n v := by
  rw [diagT_swap hdm hdp]
  exact expRisk_orth ht (permM_orth _) (permM_orth' _) _ _ hv

/-- The risk along a line, in terms of the spectrum. -/
lemma lineRisk_eq (t : Vec m p → Vec m p) {μ₀ B v z : ℝ} (n : ℕ) {u : Fin d → ℝ}
    (h : ∀ i, 0 ≤ μ₀ + √v * z * B * u i) :
    lineRisk t μ₀ B n v u z
      = (expRisk t (diagT m p fun i => (μ₀ + √v * z * B * u i) ^ 2) n v).toReal := by
  unfold lineRisk
  rw [diagT_sq h, smul_smul, flatT, ← dD_add_smul]

/-- **Lemma C.4.** For `n` large, the flat spectrum has strictly smaller risk than every other
spectrum with entries at least `α` and the same sum.  The threshold does not depend on the choice `t` of the truncation. -/
theorem interior_gap_uniform {C C₁ C₂ : ℝ} {n₀ : ℕ} (hC : 0 ≤ C) (hW : WeightedBound m p d C)
    (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) (hdm : d < m) (hdp : d < p)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∀ α, 0 < α → α < τ / d → ∃ N, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ n ≥ N, ∀ l ∈ Spectra d τ, (∀ i, α ≤ l i) →
      l ≠ (fun _ => τ / d) → (expRisk t (diagT m p fun _ : Fin d => τ / d) n (σ ^ 2 / n)).toReal
        < (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal := by
  intro α hα _
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set μ := √(τ / d) with hμd
  have hμ : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hμ2 : μ ^ 2 = τ / d := Real.sq_sqrt (by positivity)
  set s₀ := min α (μ ^ 2 / 4) with hs₀
  have hs0 : 0 < s₀ := lt_min hα (by positivity)
  set K₁ := |C * C₁| / s₀ ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨w, C₀, hC₀, hw, hwp, n₁, hint⟩ := avg_interp hG hdm.le hdp.le
  -- the constant `3 (m - d) (p - d)`
  set q : ℝ := ((m : ℝ) - d) * (p - d) with hq
  have hq0 : 0 < q := mul_pos (sub_pos.2 (Nat.cast_lt.2 hdm)) (sub_pos.2 (Nat.cast_lt.2 hdp))
  -- the radius
  obtain ⟨B, hB, hBig⟩ : ∃ B : ℝ, 0 < B ∧ (22 * C₀ + 2) * K₁ + 1 < q * μ⁻¹ ^ 4 * B ^ 2 := by
    set X := (22 * C₀ + 2) * K₁ + 1 with hX
    have hX1 : 1 ≤ X := by rw [hX]; linarith [show 0 ≤ (22 * C₀ + 2) * K₁ by positivity]
    set y := q * μ⁻¹ ^ 4 with hy
    have hy0 : 0 < y := by positivity
    refine ⟨√(2 * X / y), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hy0.ne']
    linarith
  obtain ⟨K₂, hK₂, hline⟩ := hint μ hμ B hB.le
  set M := 3 * q + 1 with hM
  -- the conditions on `n`
  have hv : Tendsto (fun n : ℕ => √(σ ^ 2 / n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (σ ^ 2))
    rwa [Real.sqrt_zero] at this
  have ev1 : ∀ᶠ n : ℕ in atTop, B * √(σ ^ 2 / n) < μ / 2 := by
    have h := hv.const_mul B
    rw [mul_zero] at h
    exact h.eventually_lt_const (by positivity)
  have ev2 : ∀ᶠ n : ℕ in atTop,
      (2 * K₂ + (22 * C₀ + 2) * (M * (d * (22 * μ⁻¹ ^ 5 * B ^ 3)))) * √(σ ^ 2 / n) < 1 := by
    have h := hv.const_mul (2 * K₂ + (22 * C₀ + 2) * (M * (d * (22 * μ⁻¹ ^ 5 * B ^ 3))))
    rw [mul_zero] at h
    exact h.eventually_lt_const one_pos
  have ev3 := (tendsto_meanC (m := m) hG hd).eventually_const_lt (show q < 3 * q by linarith)
  have ev4 := (tendsto_meanC (m := m) hG hd).eventually_lt_const (show 3 * q < M by linarith)
  have ev5 := hv.eventually_lt_const one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨max N (max n₀ (max n₁ 1)), fun t ht n hn l hl hlα hne => ?_⟩
  have hnN : N ≤ n := by omega
  have hn0 : n₀ ≤ n := by omega
  have hn1 : n₁ ≤ n := by omega
  have hnp : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := hN n hnN
  set v := σ ^ 2 / (n : ℝ) with hvd
  have hv0 : 0 < v := by positivity
  set r := √v with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hv0
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv0.le
  have hv1 : v ≤ 1 := by rw [← hr2]; nlinarith
  obtain ⟨L, hL⟩ := hline t ht n hn1 v hv0 hv1
  -- the risk along lines
  have hpos : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 → ∀ i,
      0 ≤ μ + r * z * B * u i := by
    intro u hu z h0 h1 i
    have h2 : |z * u i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [hu i, abs_nonneg (u i)]
    have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 (by positivity : 0 ≤ B * r)
    have e : r * z * B * u i = B * r * (z * u i) := by ring
    rw [e]; linarith
  have hLR : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 →
      lineRisk t μ B n v u z
        = (expRisk t (diagT m p fun i => (μ + r * z * B * u i) ^ 2) n v).toReal :=
    fun u hu z h0 h1 => lineRisk_eq t n (hpos u hu z h0 h1)
  have hL' : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 →
      |(expRisk t (diagT m p fun i => (μ + r * z * B * u i) ^ 2) n v).toReal
          - (expRisk t (diagT m p fun i => (μ + r * 0 * B * u i) ^ 2) n v).toReal
          - (∑ i, u i * L i) * z
          - ∑ k ∈ Finset.range 11,
              (expRisk t (diagT m p fun i => (μ + r * node 10 k * B * u i) ^ 2) n v).toReal * w k z|
        ≤ K₂ * r ^ 7 * z ^ 2 := by
    intro u hu z h0 h1
    have h := hL u hu z h0 h1
    rw [hLR u hu z h0 h1, hLR u hu 0 le_rfl zero_le_one] at h
    have e : ∑ k ∈ Finset.range 11, lineRisk t μ B n v u (node 10 k) * w k z
        = ∑ k ∈ Finset.range 11,
          (expRisk t (diagT m p fun i => (μ + r * node 10 k * B * u i) ^ 2) n v).toReal * w k z :=
      Finset.sum_congr rfl fun k hk => by
        obtain ⟨a0, a1⟩ := node_mem (D := 10) hk
        rw [hLR u hu _ a0 a1]
    rwa [e] at h
  -- the linear coefficients agree
  have hsym : ∀ i j, L i = L j := by
    intro i j
    refine linear_coeff_unique (K := 2 * (K₂ * r ^ 7)) fun z h0 h1 => ?_
    have a1 := hL' _ (abs_single_le i) z h0 h1
    have a2 := hL' _ (abs_single_le j) z h0 h1
    have sw : ∀ s : ℝ, expRisk t (diagT m p fun k =>
        (μ + r * s * B * (Pi.single i (1 : ℝ) : Fin d → ℝ) k) ^ 2) n v
        = expRisk t (diagT m p fun k =>
        (μ + r * s * B * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) ^ 2) n v := by
      intro s
      rw [← expRisk_swap hdm.le hdp.le ht n hv0 i j fun k =>
        (μ + r * s * B * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) ^ 2]
      congr 2; funext k
      have : (Pi.single i (1 : ℝ) : Fin d → ℝ) k
          = (Pi.single j (1 : ℝ) : Fin d → ℝ) (Equiv.swap i j k) := by
        simp only [Pi.single_apply]
        have : (Equiv.swap i j k = j) ↔ k = i := by
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        simp only [this]
      rw [this]
    simp only [sw] at a1
    have s1 : ∀ i : Fin d, ∑ k, (Pi.single i (1 : ℝ) : Fin d → ℝ) k * L k = L i := by
      intro i; simp [Pi.single_apply]
    rw [s1] at a1 a2
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  -- Lemma C.3
  have hexp : ∀ l : Fin d → ℝ, (∀ i, s₀ ≤ l i) →
      |(expRisk t (diagT m p l) n v).toReal - meanA m p d σ n
          - (r ^ 2) ^ 2 * meanC m p d n * ∑ i, (l i)⁻¹| ≤ K₁ * r ^ 6 := by
    intro l hl
    have h := value_expansion hC hW hG hd hdm.le hdp.le ht hσ hn0 hs0 hl
    rw [← hvd, ← hr2] at h
    rw [← hr2]
    refine h.trans ?_
    have h1 : C * C₁ * (r ^ 2) ^ 3 / s₀ ^ 2 = C * C₁ / s₀ ^ 2 * r ^ 6 := by ring
    rw [h1, hK₁]
    gcongr
    exact le_abs_self _
  have key := gap_core hd (R := fun l => (expRisk t (diagT m p l) n v).toReal) (l := l)
    hC₀ hK₁0 hK₂ hw hwp hμ hr0 hB c1.le hs0 (min_le_right _ _) hq0 c3.le c4.le hexp hL' hsym
    hBig c2.le (fun i => (min_le_left _ _).trans (hlα i))
    (by rw [hl.2, hμ2]; field_simp) (by rw [hμ2]; exact hne)
  simp only [hμ2] at key
  exact key

/-- Lemma C.4 in the form of the hypothesis of `regimeInputs`. -/
theorem interior_gap {C C₁ C₂ : ℝ} {n₀ : ℕ} (hC : 0 ≤ C) (hW : WeightedBound m p d C)
    (hG : GramMoments p d C₁ C₂ n₀) (hd : 0 < d) (hdm : d < m) (hdp : d < p)
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) :
    ∀ α, 0 < α → α < τ / d → ∃ N, ∀ n ≥ N, ∀ l ∈ Spectra d τ, (∀ i, α ≤ l i) →
      l ≠ (fun _ => τ / d) → (expRisk t (diagT m p fun _ : Fin d => τ / d) n (σ ^ 2 / n)).toReal
        < (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal := by
  intro α hα hατ
  obtain ⟨N, hN⟩ := interior_gap_uniform hC hW hG hd hdm hdp hσ hτ α hα hατ
  exact ⟨N, hN t ht⟩

/-- **Lemma C.4 without inputs.** -/
theorem interior_flat_optimal (hd : 0 < d) (hdm : d < m) (hdp : d < p)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∀ α, 0 < α → α < τ / d → ∃ N, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      ∀ n ≥ N, ∀ l ∈ Spectra d τ, (∀ i, α ≤ l i) →
      l ≠ (fun _ => τ / d) → (expRisk t (diagT m p fun _ : Fin d => τ / d) n (σ ^ 2 / n)).toReal
        < (expRisk t (diagT m p l) n (σ ^ 2 / n)).toReal := by
  obtain ⟨C, hC, hW⟩ := exists_weightedBound hd hdm hdp
  obtain ⟨C₁, C₂, n₀, -, hG⟩ := exists_gramMoments hd hdp
  exact interior_gap_uniform hC hW hG hd hdm hdp hσ hτ

end JepaIsotropy

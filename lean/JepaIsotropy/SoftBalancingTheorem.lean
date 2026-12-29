import JepaIsotropy.SoftBalancingCond
import JepaIsotropy.InverseGram2

/-!
# Theorem C.6: soft spectral balancing lowers the risk near predictive isotropy

`ermFit` is the ERM `B̂ = [T Q_n^{1/2} + √v G]_d Q_n^{-1/2}` in the form (eq:bal_En), and `coefRisk F`
is the coefficient risk `E ‖F(B̂) - T‖_F²` of the estimator `F(B̂)`.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {m p d n : ℕ}

/-! ### Definitions -/

/-- The ERM `[T Q^{1/2} + √v G]_d Q^{-1/2}`. -/
noncomputable def ermFit (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (g : Vec m p) : Matrix (Fin m) (Fin p) ℝ :=
  toM (t (ofM (T * CFC.sqrt Q) + √v • g)) * (CFC.sqrt Q)⁻¹

/-- The coefficient risk `E ‖F(B̂) - T‖_F²`, averaged over `G` and the sample Gram matrix. -/
noncomputable def coefRisk (F : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ)
    (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) (v : ℝ) : ENNReal :=
  ∫⁻ z, ∫⁻ g, ENNReal.ofReal (frobSq (F (ermFit t T v (gramOf z) g) - T))
    ∂(stdGaussian (Vec m p)) ∂(rows n p)

/-- `k = d (m + p - d)`. -/
noncomputable def balK (m p d : ℕ) : ℝ := d * (m + p - d)

/-- `C_d = d + 1 - 2 / d`. -/
noncomputable def balC (d : ℕ) : ℝ := d + 1 - 2 / d

/-- `c_* = (k - 2)² / C_d`. -/
noncomputable def balStrength (m p d : ℕ) : ℝ := (balK m p d - 2) ^ 2 / balC d

/-- `ζ₀ = (k - 2)² / (2 c_* (k + 2) + c_*²)`. -/
noncomputable def balRadius (m p d : ℕ) : ℝ :=
  (balK m p d - 2) ^ 2 / (2 * balStrength m p d * (balK m p d + 2) + balStrength m p d ^ 2)

/-- `ζ(T) = ∑ (λ_i / τ - 1 / d)²`. -/
noncomputable def balDev (d : ℕ) (T : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, (lam T i / frobSq T - 1 / d) ^ 2

/-! ### Step 4: the sign of the coefficient -/

lemma trace_spec {V : Matrix (Fin p) (Fin p) ℝ} (hV : Vᵀ * V = 1) (e : Fin p → ℝ) :
    (spec V e).trace = ∑ i, e i := by
  rw [spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]

/-- The power sums of the spectrum. -/
lemma trace_powers {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank = d) :
    frobSq T = ∑ i ∈ Finset.range d, lam T i ∧
    (gram T * gram T).trace = ∑ i ∈ Finset.range d, lam T i ^ 2 ∧
    (gram T * gram T * gram T).trace = ∑ i ∈ Finset.range d, lam T i ^ 3 := by
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have hdp : d ≤ p := by rw [← hT]; simpa using T.rank_le_width
  have hs : gram T = spec V fun i => lam T i := hV.spec
  have hsum : ∀ k : ℕ, k ≠ 0 → ∑ i : Fin p, lam T i ^ k = ∑ i ∈ Finset.range d, lam T i ^ k := by
    intro k hk
    rw [← Finset.sum_range (fun i => lam T i ^ k)]
    refine (Finset.sum_subset (by simpa using hdp) fun i _ hi => ?_).symm
    rw [lam_eq_zero_of_rank_le hT.le (by simpa using hi), zero_pow hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [frobSq_eq_trace, ← gram, hs, trace_spec hV.orth]
    simpa using hsum 1 one_ne_zero
  · rw [hs, spec_mul hV.orth, trace_spec hV.orth, ← hsum 2 two_ne_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hs, spec_mul hV.orth, spec_mul hV.orth, trace_spec hV.orth, ← hsum 3 three_ne_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma bal_constants_pos (hd : 2 ≤ d) (hdm : d < m) (hdp : d < p) :
    8 ≤ balK m p d ∧ 2 ≤ balC d ∧ 0 < balStrength m p d := by
  have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) + 1 ≤ m := by exact_mod_cast hdm
  have h3 : (d : ℝ) + 1 ≤ p := by exact_mod_cast hdp
  have hk : 8 ≤ balK m p d := by rw [balK]; nlinarith
  have hC : 2 ≤ balC d := by
    have : 2 / (d : ℝ) ≤ 1 := (div_le_one₀ (by linarith)).2 h1
    rw [balC]; linarith
  refine ⟨hk, hC, div_pos (pow_pos (by linarith) 2) (by linarith)⟩

/-- **Step 4 of the proof of Theorem C.6.**  The coefficient of `v²` in (eq:bal_signed) is negative
at `c = c_*` when `ζ(T) < ζ₀`. -/
theorem bal_coefficient_neg (hd : 2 ≤ d) (hdm : d < m) (hdp : d < p)
    {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank = d) (hr : 0 < frobSq T)
    (hζ : balDev d T < balRadius m p d) :
    balStrength m p d ^ 2 * ((gram T * gram T * gram T).trace / frobSq T ^ 4
          - (gram T * gram T).trace ^ 2 / frobSq T ^ 5)
        - 2 * balStrength m p d * ((m + p + 1) / frobSq T
          - (d * (m + p - d) + 2) * (gram T * gram T).trace / frobSq T ^ 3) < 0 := by
  obtain ⟨hk, hC, hc⟩ := bal_constants_pos hd hdm hdp
  obtain ⟨h1, h2, h3⟩ := trace_powers hT
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [h2, h3]
  set τ := frobSq T with hτ
  set c := balStrength m p d with hcd
  set ζ := balDev d T with hζd
  let π : ℕ → ℝ := fun i => lam T i / τ
  have hπ0 : ∀ i, 0 ≤ π i := fun i => div_nonneg (lam_nonneg T i) hr.le
  have hlπ : ∀ i, lam T i = τ * π i := fun i => by simp only [π]; field_simp
  have s1 : ∑ i ∈ Finset.range d, π i = 1 := by
    simp only [π]; rw [← Finset.sum_div, ← h1, div_self hr.ne']
  have hπ1 : ∀ i ∈ Finset.range d, π i ≤ 1 := fun i hi => by
    rw [← s1]; exact Finset.single_le_sum (fun j _ => hπ0 j) hi
  set u₂ := ∑ i ∈ Finset.range d, π i ^ 2 with hu₂
  set u₃ := ∑ i ∈ Finset.range d, π i ^ 3 with hu₃
  have t2 : ∑ i ∈ Finset.range d, lam T i ^ 2 = τ ^ 2 * u₂ := by
    rw [hu₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hlπ]; ring
  have t3 : ∑ i ∈ Finset.range d, lam T i ^ 3 = τ ^ 3 * u₃ := by
    rw [hu₃, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hlπ]; ring
  have hζ2 : ζ = u₂ - 1 / d := by
    have e : ∀ i ∈ Finset.range d, (lam T i / τ - 1 / d) ^ 2
        = π i ^ 2 - 2 / d * π i + (1 / d) ^ 2 := fun i _ => by simp only [π]; ring
    rw [hζd, balDev, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, s1, ← hu₂]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  -- `V_T ≤ ζ(T)`
  have hV : u₃ - u₂ ^ 2 ≤ ζ := by
    have e : ∑ i ∈ Finset.range d, π i * (π i - 1 / d) ^ 2
        = u₃ - 2 / d * u₂ + (1 / d) ^ 2 := by
      have e1 : ∀ i ∈ Finset.range d, π i * (π i - 1 / d) ^ 2
          = π i ^ 3 - 2 / d * π i ^ 2 + (1 / d) ^ 2 * π i := fun i _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, s1, mul_one]
    have e2 : ∑ i ∈ Finset.range d, π i * (π i - 1 / d) ^ 2 ≤ ζ := by
      rw [hζd, balDev]
      exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (sq_nonneg _) (hπ1 i hi)
    have e3 : u₃ - 2 / d * u₂ + (1 / d) ^ 2 = u₃ - u₂ ^ 2 + (u₂ - 1 / d) ^ 2 := by ring
    have := sq_nonneg (u₂ - 1 / d)
    linarith
  -- `D_T = C_d - (k + 2) ζ(T)`
  have hD : (m : ℝ) + p + 1 - (balK m p d + 2) * u₂ = balC d - (balK m p d + 2) * ζ := by
    rw [hζ2, balC, balK]; field_simp; ring
  have hcC : c * balC d = (balK m p d - 2) ^ 2 := by
    rw [hcd, balStrength]; field_simp
  have hden : 0 < 2 * c * (balK m p d + 2) + c ^ 2 := by positivity
  have hζ' : ζ * (2 * c * (balK m p d + 2) + c ^ 2) < (balK m p d - 2) ^ 2 := by
    rw [balRadius, ← hcd, lt_div_iff₀ hden] at hζ; exact hζ
  have e : c ^ 2 * ((∑ i ∈ Finset.range d, lam T i ^ 3) / τ ^ 4
        - (∑ i ∈ Finset.range d, lam T i ^ 2) ^ 2 / τ ^ 5)
      - 2 * c * ((m + p + 1) / τ
        - (d * (m + p - d) + 2) * (∑ i ∈ Finset.range d, lam T i ^ 2) / τ ^ 3)
      = (c ^ 2 * (u₃ - u₂ ^ 2) - 2 * c * (m + p + 1 - (balK m p d + 2) * u₂)) / τ := by
    rw [t2, t3, ← balK]; field_simp
  rw [e, hD]
  refine div_neg_of_neg_of_pos ?_ hr
  have h4 := mul_le_mul_of_nonneg_left hV (sq_nonneg c)
  have h5 : 0 < (balK m p d - 2) ^ 2 := pow_pos (by linarith) 2
  nlinarith

/-! ### The root of the sample Gram matrix -/

section root

variable {Q : Matrix (Fin p) (Fin p) ℝ}

lemma norm_root_inv (hQ : 0 ≤ Q) : ‖(CFC.sqrt Q)⁻¹‖ ^ 2 = ‖Q⁻¹‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt Q)⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, root_symm,
    ← Matrix.mul_inv_rev, root_mul hQ] at h
  rw [h, sq]

lemma norm_root_sub_one (hQ : 0 ≤ Q) : ‖CFC.sqrt Q - 1‖ ≤ ‖Q - 1‖ := by
  set S := CFC.sqrt Q with hS
  have hps : S.PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hpd : (S + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hps
  have hdet : IsUnit (S + 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hK : ‖(S + 1)⁻¹‖ ≤ 1 := by
    refine norm_inv_le_one hdet fun x => ?_
    have e : nsq ((S + 1) *ᵥ x) = nsq (S *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ x)) + nsq x := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, nsq_eq_dot, nsq_eq_dot, nsq_eq_dot,
        dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (S *ᵥ x) x]
      ring
    have h1 : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hps.dotProduct_mulVec_nonneg x
    have h2 := nsq_nonneg (S *ᵥ x)
    rw [e]; linarith
  have e : S - 1 = (Q - 1) * (S + 1)⁻¹ := by
    have h1 : (S - 1) * (S + 1) = Q - 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, root_mul hQ, Matrix.mul_one, Matrix.one_mul]; abel
    rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [e]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hK)

end root

/-! ### The average over the sample Gram matrix -/

lemma young_aux {n : ℝ} (hn : 0 < n) (s y q : ℝ) :
    (1 + y ^ 4) * (s + q ^ 2) ≤ s * (1 + y ^ 4) + n⁻¹ * (1 + y ^ 8) + n * q ^ 4 := by
  have h1 : 0 ≤ n⁻¹ * ((1 + y ^ 4) - n * q ^ 2) ^ 2 := by positivity
  have h2 : n⁻¹ * ((1 + y ^ 4) - n * q ^ 2) ^ 2
      = n⁻¹ * (1 + y ^ 4) ^ 2 - 2 * ((1 + y ^ 4) * q ^ 2) + n * q ^ 4 := by
    field_simp; ring
  have h3 : n⁻¹ * (1 + y ^ 4) ^ 2 ≤ n⁻¹ * (2 * (1 + y ^ 8)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (1 - y ^ 4)]
  have h4 : 0 ≤ n * q ^ 4 := by positivity
  linarith

lemma sum_aux {s w a b e C₄ C₈ C : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (h4 : 0 ≤ C₄) (h8 : 0 ≤ C₈)
    (hC : 0 ≤ C) (ha : a ≤ C₄) (hb : b ≤ C₈) (he : e ≤ C * w) :
    s * (1 + a) + w * (1 + b) + e ≤ (1 + C₄ + (1 + C₈) + C) * (s + w) := by
  have h1 := mul_le_mul_of_nonneg_left ha hs
  have h2 := mul_le_mul_of_nonneg_left hb hw
  nlinarith [mul_nonneg h4 hw, mul_nonneg h8 hs, mul_nonneg hC hs]

lemma error_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y q : Ω → ℝ} {n s C₄ C₈ C : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (h4 : 0 ≤ C₄) (h8 : 0 ≤ C₈)
    (hC : 0 ≤ C) (i4 : Integrable (fun z => y z ^ 4) μ) (b4 : ∫ z, y z ^ 4 ∂μ ≤ C₄)
    (i8 : Integrable (fun z => y z ^ 8) μ) (b8 : ∫ z, y z ^ 8 ∂μ ≤ C₈)
    (i : Integrable (fun z => q z ^ 4) μ) (b : ∫ z, q z ^ 4 ∂μ ≤ C / n ^ 2) :
    ∃ u : Ω → ℝ, Integrable u μ ∧ (∀ z, 0 ≤ u z) ∧
      (∀ z, (1 + y z ^ 4) * (s + q z ^ 2) ≤ u z) ∧
      ∫ z, u z ∂μ ≤ (1 + C₄ + (1 + C₈) + C) * (s + n⁻¹) := by
  have j4 : Integrable (fun z => s * (1 + y z ^ 4)) μ := ((integrable_const 1).add i4).const_mul _
  have j8 : Integrable (fun z => n⁻¹ * (1 + y z ^ 8)) μ :=
    ((integrable_const 1).add i8).const_mul _
  have j : Integrable (fun z => n * q z ^ 4) μ := i.const_mul _
  have j48 : Integrable (fun z => s * (1 + y z ^ 4) + n⁻¹ * (1 + y z ^ 8)) μ := j4.add j8
  refine ⟨fun z => s * (1 + y z ^ 4) + n⁻¹ * (1 + y z ^ 8) + n * q z ^ 4, j48.add j,
    fun z => by positivity, fun z => young_aux hn _ _ _, ?_⟩
  rw [integral_add j48 j, integral_add j4 j8, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add (integrable_const _) i4,
    integral_add (integrable_const _) i8]
  simp only [integral_const, probReal_univ, one_smul]
  refine sum_aux hs (inv_nonneg.2 hn.le) h4 h8 hC b4 b8 ?_
  calc _ ≤ n * (C / n ^ 2) := mul_le_mul_of_nonneg_left b hn.le
    _ = _ := by field_simp

/-- The error of `cond_change`, averaged over the sample, tends to zero. -/
lemma gram_error (p : ℕ) : ∃ C ≥ 0, ∀ n ≥ p + 17, ∀ v : ℝ, 0 ≤ v →
    ∃ u : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ, Integrable u (rows n p) ∧ (∀ z, 0 ≤ u z) ∧
      (∀ z, (1 + ‖(gramOf z)⁻¹‖ ^ 4) * (√v + ‖gramOf z - 1‖ ^ 2) ≤ u z) ∧
      ∫ z, u z ∂(rows n p) ≤ C * (√v + (n : ℝ)⁻¹) := by
  obtain ⟨C₄, hC₄, h₄⟩ := integral_norm_inv_pow_bdd p 4
  obtain ⟨C₈, hC₈, h₈⟩ := integral_norm_inv_pow_bdd p 8
  obtain ⟨C, hC, h⟩ := integral_norm_sub_one_pow_le p
  refine ⟨1 + C₄ + (1 + C₈) + C, by positivity, fun n hn v hv => ?_⟩
  obtain ⟨i4, b4⟩ := h₄ n (by omega)
  obtain ⟨i8, b8⟩ := h₈ n (by omega)
  obtain ⟨i, b⟩ := h n (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact error_avg (y := fun z => ‖(gramOf z)⁻¹‖) (q := fun z => ‖gramOf z - 1‖) hn'
    (Real.sqrt_nonneg v) hC₄ hC₈ hC i4 b4 i8 b8 i b

/-! ### Independence of the choice of the truncation -/

lemma coefRisk_congr (F : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ)
    {t t' : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (ht' : ∀ x, IsBest (lowRank d) x (t' x)) (T : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) {v : ℝ}
    (hv : 0 < v) : coefRisk F t T n v = coefRisk F t' T n v := by
  refine lintegral_congr fun z => lintegral_congr_ae ?_
  filter_upwards [ae_differentiable_affine (lowRank d) (ofM (T * CFC.sqrt (gramOf z)))
    (Real.sqrt_pos.2 hv).ne'] with g hg
  rw [ermFit, ermFit, (ht _).unique (ht' _) hg]

/-- With `F` the identity, `coefRisk` is `r_n(T)`. -/
lemma coefRisk_id (t : Vec m p → Vec m p) (T : Matrix (Fin m) (Fin p) ℝ) (hn : p ≤ n) (v : ℝ) :
    coefRisk id t T n v = expRisk t T n v := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isUnit_gramOf hn] with z hz
  refine lintegral_congr fun g => ?_
  have hR := root_det (gramOf_nonneg z) hz
  rw [norm_sq_eq, toM_lr, Matrix.one_mul, toM_sub, toM_ofM, Matrix.sub_mul, Matrix.mul_assoc T,
    Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
  rfl

/-! ### The theorem -/

lemma lintegral_loss {f : Vec m p → ℝ} (hf : Integrable f (stdGaussian (Vec m p)))
    (h0 : ∀ g, 0 ≤ f g) : ∫⁻ g, ENNReal.ofReal (f g) ∂(stdGaussian (Vec m p))
      = ENNReal.ofReal (∫ g, f g ∂(stdGaussian (Vec m p))) :=
  (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)).symm

/-- `r_n(T)` is finite. -/
lemma expRisk_ne_top_of_unit {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank ≤ d) {t : Vec m p → Vec m p}
    (ht : ∀ x, IsBest (lowRank d) x (t x)) (hn : p + 3 ≤ n) {v : ℝ} (hv : 0 < v) :
    expRisk t T n v ≠ ⊤ := by
  obtain ⟨C, -, h⟩ := integral_norm_inv_pow_bdd p 1
  obtain ⟨i, -⟩ := h n (by omega)
  simp only [pow_one] at i
  set I := ∫ g : Vec m p, (1 + ‖g‖) ^ 2 ∂(stdGaussian (Vec m p)) with hI
  have h1 : expRisk t T n v ≤ ∫⁻ z, ENNReal.ofReal (4 * v * I * ‖(gramOf z)⁻¹‖) ∂(rows n p) := by
    refine lintegral_mono fun z => ?_
    obtain ⟨j1, j2⟩ := integrable_lossE ht hT hv (CFC.sqrt (gramOf z))
    refine (lintegral_loss j1 fun g => sq_nonneg _).le.trans (ENNReal.ofReal_le_ofReal (j2.trans ?_))
    rw [norm_root_inv (gramOf_nonneg z)]
    exact le_of_eq (by ring)
  exact ne_top_of_le_ne_top (i.const_mul (4 * v * I)).lintegral_lt_top.ne h1

/-- The comparison for a general strength `c`: if the coefficient `γ` of `v²` in (eq:bal_signed) is
negative, balancing has the lower risk for all large `n`. -/
theorem balance_lt_of_neg {c : ℝ} (hc : 0 ≤ c) (hd : 0 < d) {T : Matrix (Fin m) (Fin p) ℝ}
    (hT : T.rank = d) {σ : ℝ} (hσ : 0 < σ)
    (hγ : c ^ 2 * ((gram T * gram T * gram T).trace / frobSq T ^ 4
          - (gram T * gram T).trace ^ 2 / frobSq T ^ 5)
        - 2 * c * ((m + p + 1) / frobSq T
          - (d * (m + p - d) + 2) * (gram T * gram T).trace / frobSq T ^ 3) < 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      coefRisk (balance c (σ ^ 2 / n)) t T n (σ ^ 2 / n) < coefRisk id t T n (σ ^ 2 / n) := by
  choose t₀ ht₀ using fun x : Vec m p => exists_best d x
  have hlim := tendsto_meanJ hc hd hT ht₀
  generalize c ^ 2 * ((gram T * gram T * gram T).trace / frobSq T ^ 4
          - (gram T * gram T).trace ^ 2 / frobSq T ^ 5)
        - 2 * c * ((m + p + 1) / frobSq T
          - (d * (m + p - d) + 2) * (gram T * gram T).trace / frobSq T ^ 3) = γ at hγ hlim
  set η := -γ / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨v₀, hv₀, K, hK, hcond⟩ := cond_change hc hd hT ht₀ hlim hη0
  obtain ⟨C, hC, herr⟩ := gram_error p
  have hvn : Tendsto (fun n : ℕ => σ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsn : Tendsto (fun n : ℕ => K * (C * (√(σ ^ 2 / (n : ℝ)) + (n : ℝ)⁻¹))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hvn
    rw [Real.sqrt_zero] at h1
    have h2 := ((h1.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul C).const_mul K
    simpa using h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hvn.eventually_lt_const hv₀).and
    (hsn.eventually_le_const hη0)).and (eventually_ge_atTop (p + 17)))
  refine ⟨N, fun n hn t ht => ?_⟩
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set v := σ ^ 2 / (n : ℝ) with hv
  have hv0 : 0 < v := by positivity
  rw [coefRisk_congr _ ht ht₀ T n hv0, coefRisk_congr id ht ht₀ T n hv0,
    coefRisk_id t₀ T (by omega) v]
  have hfin := expRisk_ne_top_of_unit hT.le ht₀ (by omega : p + 3 ≤ n) hv0
  obtain ⟨u, iu, u0, hu, hub⟩ := herr n hn3 v hv0.le
  -- the comparison for almost every sample
  have hae : ∀ᵐ z ∂(rows n p), ∫⁻ g, ENNReal.ofReal
        (frobSq (balance c v (ermFit t₀ T v (gramOf z) g) - T)) ∂(stdGaussian (Vec m p))
        + ENNReal.ofReal (3 * η * v ^ 2)
      ≤ condRisk t₀ T (gramOf z) v + ENNReal.ofReal (v ^ 2 * K * u z) := by
    filter_upwards [ae_isUnit_gramOf (by omega : p ≤ n)] with z hz
    have hQ := gramOf_nonneg z
    have hR := root_det hQ hz
    obtain ⟨iB, hB⟩ := hcond v hv0 hn1 (CFC.sqrt (gramOf z)) hR
    obtain ⟨iE, -⟩ := integrable_lossE ht₀ hT.le hv0 (CFC.sqrt (gramOf z))
    have e1 : ∫⁻ g, ENNReal.ofReal
        (frobSq (balance c v (ermFit t₀ T v (gramOf z) g) - T)) ∂(stdGaussian (Vec m p))
        = ENNReal.ofReal (∫ g, lossB c t₀ T v (CFC.sqrt (gramOf z)) g ∂(stdGaussian (Vec m p))) := by
      rw [← lintegral_loss iB fun g => sq_nonneg _]
      refine lintegral_congr fun g => ?_
      rw [lossB, norm_sq_eq]; rfl
    have e2 : condRisk t₀ T (gramOf z) v
        = ENNReal.ofReal (∫ g, lossE t₀ T v (CFC.sqrt (gramOf z)) g ∂(stdGaussian (Vec m p))) :=
      lintegral_loss iE fun g => sq_nonneg _
    have hB0 : 0 ≤ ∫ g, lossB c t₀ T v (CFC.sqrt (gramOf z)) g ∂(stdGaussian (Vec m p)) :=
      integral_nonneg fun g => sq_nonneg _
    have hE0 : 0 ≤ ∫ g, lossE t₀ T v (CFC.sqrt (gramOf z)) g ∂(stdGaussian (Vec m p)) :=
      integral_nonneg fun g => sq_nonneg _
    rw [e1, e2, ← ENNReal.ofReal_add hB0 (by positivity),
      ← ENNReal.ofReal_add hE0 (mul_nonneg (by positivity) (u0 z))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : ‖(CFC.sqrt (gramOf z))⁻¹‖ ^ 8 = ‖(gramOf z)⁻¹‖ ^ 4 := by
      rw [← norm_root_inv hQ]; ring
    have h9 : (1 + ‖(CFC.sqrt (gramOf z))⁻¹‖ ^ 8) * (√v + ‖CFC.sqrt (gramOf z) - 1‖ ^ 2) ≤ u z := by
      rw [h8]
      refine le_trans ?_ (hu z)
      have := norm_root_sub_one hQ
      gcongr
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 hK) (sq_nonneg v)
    have h11 : γ = -(4 * η) := by rw [hη]; ring
    rw [h11] at hB
    linarith
  have h1 := lintegral_mono_ae hae
  have hum : AEMeasurable (fun z => ENNReal.ofReal (v ^ 2 * K * u z)) (rows n p) :=
    (iu.aemeasurable.const_mul _).ennreal_ofReal
  rw [lintegral_add_right _ measurable_const, lintegral_add_right' _ hum, lintegral_const,
    measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal (iu.const_mul _)
      (Eventually.of_forall fun z => mul_nonneg (by positivity) (u0 z)), integral_const_mul] at h1
  have h2 : v ^ 2 * K * ∫ z, u z ∂(rows n p) ≤ η * v ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hub hK
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hn2) (sq_nonneg v)
    linarith
  have h3 := h1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal h2) _)
  have h4 : ENNReal.ofReal (η * v ^ 2) < ENNReal.ofReal (3 * η * v ^ 2) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have : 0 < η * v ^ 2 := by positivity
    linarith
  by_contra hcon
  push Not at hcon
  have h5 : expRisk t₀ T n v + ENNReal.ofReal (η * v ^ 2)
      < expRisk t₀ T n v + ENNReal.ofReal (3 * η * v ^ 2) := ENNReal.add_lt_add_left hfin h4
  exact absurd (h5.trans_le ((add_le_add_left hcon _).trans h3)) (lt_irrefl _)

/-- **Theorem C.6 (fixed-task benefit of soft spectral balancing).**  Let `T` have rank `d ≥ 2`,
with `d < m` and `d < p`, and `ζ(T) < ζ₀`.  There is `N` such that for all `n ≥ N` the balanced ERM
at strength `c_*` has a lower coefficient risk than the ERM. -/
theorem soft_balancing (hd : 2 ≤ d) (hdm : d < m) (hdp : d < p) {T : Matrix (Fin m) (Fin p) ℝ}
    (hT : T.rank = d) {σ : ℝ} (hσ : 0 < σ) (hζ : balDev d T < balRadius m p d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : Vec m p → Vec m p, (∀ x, IsBest (lowRank d) x (t x)) →
      coefRisk (balance (balStrength m p d) (σ ^ 2 / n)) t T n (σ ^ 2 / n)
        < coefRisk id t T n (σ ^ 2 / n) := by
  have hr : 0 < frobSq T := by
    refine lt_of_le_of_ne (frobSq_nonneg T) fun h => ?_
    have h1 : ofM T = 0 := by
      have h2 : ‖ofM T‖ ^ 2 = 0 := (norm_sq_eq (ofM T)).trans h.symm
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    have h3 : T = 0 := congrArg toM h1
    rw [h3, Matrix.rank_zero] at hT; omega
  exact balance_lt_of_neg (bal_constants_pos hd hdm hdp).2.2.le (by omega) hT hσ
    (bal_coefficient_neg hd hdm hdp hT hr hζ)

end JepaIsotropy

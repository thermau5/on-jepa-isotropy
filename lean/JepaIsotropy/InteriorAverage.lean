import JepaIsotropy.InteriorLoss
import JepaIsotropy.GramMoments

/-!
# The average over the sample Gram matrix (Lemma C.4)

`avg_interp` integrates `meanLoss_interp` over the sample.  The integrands are measurable because
`Q ↦ Q^{1/2}` is continuous and the truncation agrees almost everywhere with a measurable one.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder NNReal

variable {m p n d : ℕ}

/-! ### Measurability -/

lemma continuous_sqrt_gramOf :
    Continuous fun z : Fin n → EuclideanSpace ℝ (Fin p) => CFC.sqrt (gramOf z) := by
  unfold CFC.sqrt
  exact Continuous.cfcₙ_nnreal_of_mem_nhdsSet (s := Set.univ) NNReal.sqrt Filter.univ_mem
    continuous_gramOf (fun z => gramOf_nonneg z) NNReal.continuous_sqrt.continuousOn
    NNReal.sqrt_zero

lemma continuous_ofM : Continuous fun A : Matrix (Fin m) (Fin p) ℝ => ofM A :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

lemma measurable_center (T : Matrix (Fin m) (Fin p) ℝ) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => ofM (T * CFC.sqrt (gramOf z)) :=
  (continuous_ofM.comp (continuous_const.matrix_mul continuous_sqrt_gramOf)).measurable

lemma measurable_errW (T : Matrix (Fin m) (Fin p) ℝ) (v : ℝ) :
    Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p =>
      errW (grad (lowRank d)) (T * CFC.sqrt (gramOf q.1)) v q.2 := by
  have h1 : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p =>
      ofM (T * CFC.sqrt (gramOf q.1)) := (measurable_center T).comp measurable_fst
  have h2 : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p => √v • q.2 :=
    measurable_snd.const_smul √v
  have h3 := (measurable_grad (lowRank d : Set (Vec m p))).comp (h1.add h2)
  exact h3.sub h1

lemma measurable_vec {α : Type*} [MeasurableSpace α] {f : α → Vec m p}
    (h : ∀ i j, Measurable fun x => f x (i, j)) : Measurable f := by
  have h1 : Measurable fun x => (f x).ofLp := measurable_pi_iff.2 fun q => h q.1 q.2
  exact (WithLp.measurable_toLp 2 _).comp h1

lemma measurable_lr_inv {f : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p → Vec m p}
    (hf : Measurable f) :
    Measurable fun q => lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹ (f q) := by
  refine measurable_vec fun i j => ?_
  have e : ∀ q, lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹ (f q) (i, j)
      = ∑ k, f q (i, k) * (CFC.sqrt (gramOf q.1))⁻¹ k j := by
    intro q
    change toM (lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹ (f q)) i j = _
    rw [toM_lr, Matrix.one_mul, Matrix.mul_apply]; rfl
  simp only [e]
  have hS : ∀ a c, Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (CFC.sqrt (gramOf z) : Matrix (Fin p) (Fin p) ℝ) a c := fun a c =>
    (continuous_sqrt_gramOf.matrix_elem a c).measurable
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h1 : Measurable fun x : Vec m p => x (i, k) := by fun_prop
  exact (h1.comp hf).mul ((measurable_inv_entry hS k j).comp measurable_fst)

lemma aemeasurable_condRisk {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (T : Matrix (Fin m) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => condRisk t T (gramOf z) v := by
  have h1 := measurable_lr_inv (measurable_errW (n := n) (d := d) T v)
  have h2 : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p =>
      ENNReal.ofReal (‖lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹
        (errW (grad (lowRank d)) (T * CFC.sqrt (gramOf q.1)) v q.2)‖ ^ 2) :=
    (h1.norm.pow_const 2).ennreal_ofReal
  have h3 := h2.lintegral_prod_right' (ν := stdGaussian (Vec m p))
  have e : (fun z : Fin n → EuclideanSpace ℝ (Fin p) => condRisk t T (gramOf z) v)
      = fun z => ∫⁻ x, ENNReal.ofReal (‖lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf z))⁻¹
        (errW (grad (lowRank d)) (T * CFC.sqrt (gramOf z)) v x)‖ ^ 2) ∂(stdGaussian (Vec m p)) := by
    funext z
    refine lintegral_congr_ae ?_
    filter_upwards [errW_ae ht (T * CFC.sqrt (gramOf z)) hv] with x hx
    rw [← hx]; rfl
  rw [e]; exact h3

lemma aesm_linQ {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (T X : Matrix (Fin m) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    AEStronglyMeasurable (fun z : Fin n → EuclideanSpace ℝ (Fin p) => linQ t T X v (gramOf z))
      (rows n p) := by
  have h1 := measurable_lr_inv (measurable_errW (n := n) (d := d) T v)
  have hX : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p =>
      ofM (X * CFC.sqrt (gramOf q.1)) := (measurable_center X).comp measurable_fst
  have h2 := measurable_lr_inv hX
  have h3 : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin p)) × Vec m p =>
      ‖lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹
        (errW (grad (lowRank d)) (T * CFC.sqrt (gramOf q.1)) v q.2)‖ ^ 2
          * ⟪ofM (X * CFC.sqrt (gramOf q.1)), q.2⟫
        - 2 * √v * ⟪lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹
            (errW (grad (lowRank d)) (T * CFC.sqrt (gramOf q.1)) v q.2),
          lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt (gramOf q.1))⁻¹
            (ofM (X * CFC.sqrt (gramOf q.1)))⟫ :=
    ((h1.norm.pow_const 2).mul (hX.inner measurable_snd)).sub ((h1.inner h2).const_mul _)
  have h4 := h3.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (Vec m p))
  refine h4.aestronglyMeasurable.congr (Eventually.of_forall fun z => ?_)
  unfold linQ linL
  refine integral_congr_ae ?_
  filter_upwards [errW_ae ht (T * CFC.sqrt (gramOf z)) hv] with x hx
  rw [hx]

/-! ### The risk as an integral of `meanLoss` -/

lemma rank_dD_le (y : Fin d → ℝ) : (dD m p y).rank ≤ d := by
  unfold dD
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  simpa using Matrix.rank_le_card_height ((emb p d)ᵀ)

lemma meanLoss_eq {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x))
    (T : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) {v : ℝ} (hv : 0 < v) :
    meanLoss t T v Q = (condRisk t T Q v).toReal := by
  unfold meanLoss condRisk
  refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ?_
  exact (((lr (1 : Matrix (Fin m) (Fin m) ℝ) (CFC.sqrt Q)⁻¹).continuous.comp_aestronglyMeasurable
    (aesm_errW ht (T * CFC.sqrt Q) hv)).norm.pow 2)

lemma expRisk_eq {C₁ C₂ : ℝ} {n₀ : ℕ} (hG : GramMoments p d C₁ C₂ n₀) (hdp : d ≤ p)
    {t : Vec m p → Vec m p} (ht : ∀ x, IsBest (lowRank d) x (t x)) (hn : n₀ ≤ n)
    {T : Matrix (Fin m) (Fin p) ℝ} (hT : T.rank ≤ d) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z => meanLoss t T v (gramOf z)) (rows n p) ∧
      ∫ z, meanLoss t T v (gramOf z) ∂(rows n p) = (expRisk t T n v).toReal := by
  have hm := aemeasurable_condRisk (n := n) ht T hv
  have hfin := expRisk_ne_top hG hdp ht hn hT hv
  simp only [meanLoss_eq ht T _ hv]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hfin)

/-! ### The average -/

lemma size_moment (p : ℕ) : ∃ C, 0 ≤ C ∧ ∃ n₁, ∀ n ≥ n₁,
    Integrable (fun z => size (gramOf z)) (rows n p) ∧
      ∫ z, size (gramOf z) ∂(rows n p) ≤ C := by
  obtain ⟨A, hA, h1⟩ := integral_norm_inv_pow_bdd p 24
  obtain ⟨B, hB, h2⟩ := integral_norm_pow_le p 28
  refine ⟨2 ^ 23 * (1 + A) + 2 ^ 27 * (1 + B), by positivity, p + 2 * 24 + 1, fun n hn => ?_⟩
  obtain ⟨i1, b1⟩ := h1 n hn
  obtain ⟨i2, b2⟩ := h2 n (by omega)
  have i1' : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (2 : ℝ) ^ 23 * (1 + ‖(gramOf z)⁻¹‖ ^ 24)) (rows n p) :=
    ((integrable_const 1).add i1).const_mul _
  have i2' : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin p) =>
      (2 : ℝ) ^ 27 * (1 + ‖gramOf z‖ ^ 28)) (rows n p) :=
    ((integrable_const 1).add i2).const_mul _
  have hpt : ∀ z : Fin n → EuclideanSpace ℝ (Fin p), size (gramOf z)
      ≤ 2 ^ 23 * (1 + ‖(gramOf z)⁻¹‖ ^ 24) + 2 ^ 27 * (1 + ‖gramOf z‖ ^ 28) := by
    intro z
    have a1 := add_pow_le zero_le_one (norm_nonneg (gramOf z)⁻¹) 24
    have a2 := add_pow_le zero_le_one (norm_nonneg (gramOf z)) 28
    rw [one_pow] at a1 a2
    exact add_le_add a1 a2
  have hinv : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => ‖(gramOf z)⁻¹‖ :=
    continuous_norm.measurable.comp measurable_inv_gramOf'
  have hm : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin p) => size (gramOf z) :=
    ((hinv.const_add 1).pow_const 24).add ((continuous_gramOf.norm.measurable.const_add 1).pow_const 28)
  have hi : Integrable (fun z => size (gramOf z)) (rows n p) := by
    refine (i1'.add i2').mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by unfold size; positivity)]
    exact hpt z
  refine ⟨hi, (integral_mono hi (i1'.add i2') hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i1' i2', integral_const_mul, integral_const_mul,
    integral_add (integrable_const 1) i1, integral_add (integrable_const 1) i2]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- The risk along the line of targets. -/
noncomputable def lineRisk (t : Vec m p → Vec m p) (μ₀ B : ℝ) (n : ℕ) (v : ℝ) (u : Fin d → ℝ)
    (z : ℝ) : ℝ :=
  (expRisk t (flatT m p d μ₀ + (√v * z) • (B • dD m p u)) n v).toReal

lemma line_rank (μ₀ B s : ℝ) (u : Fin d → ℝ) :
    (flatT m p d μ₀ + s • (B • dD m p u)).rank ≤ d := by
  rw [smul_smul, flatT, ← dD_add_smul]
  exact rank_dD_le _

section interp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℝ → α → ℝ} {l σ : α → ℝ}
  {w : ℕ → ℝ → ℝ} {K : ℝ}

lemma interp_integrable (hf : ∀ z, Integrable (f z) μ) (hσ : Integrable σ μ)
    (hl : AEStronglyMeasurable l μ)
    (hb : ∀ᵐ y ∂μ, |f 1 y - f 0 y - l y * 1 - ∑ i ∈ Finset.range 11, f (node 10 i) y * w i 1|
      ≤ K * σ y * 1 ^ 2) : Integrable l μ := by
  have hsum : Integrable (fun y => ∑ i ∈ Finset.range 11, f (node 10 i) y * w i 1) μ :=
    integrable_finsetSum _ fun i _ => (hf _).mul_const _
  have i1 : Integrable (fun y => f 1 y - f 0 y
      - ∑ i ∈ Finset.range 11, f (node 10 i) y * w i 1) μ := ((hf 1).sub (hf 0)).sub hsum
  refine (i1.abs.add (hσ.const_mul K)).mono' hl ?_
  filter_upwards [hb] with y hy
  simp only [Pi.add_apply]
  rw [mul_one, one_pow, mul_one] at hy
  rw [Real.norm_eq_abs]
  generalize ∑ i ∈ Finset.range 11, f (node 10 i) y * w i 1 = s at *
  have e : l y = (f 1 y - f 0 y - s) - (f 1 y - f 0 y - l y - s) := by ring
  calc |l y| = |(f 1 y - f 0 y - s) - (f 1 y - f 0 y - l y - s)| := by rw [← e]
    _ ≤ |f 1 y - f 0 y - s| + |f 1 y - f 0 y - l y - s| := abs_sub _ _
    _ ≤ _ := by linarith

lemma interp_integral (hf : ∀ z, Integrable (f z) μ) (hσ : Integrable σ μ) (hl : Integrable l μ)
    {A : ℝ} (hK : 0 ≤ K) (hA : ∫ y, σ y ∂μ ≤ A) {z : ℝ}
    (hb : ∀ᵐ y ∂μ, |f z y - f 0 y - l y * z - ∑ i ∈ Finset.range 11, f (node 10 i) y * w i z|
      ≤ K * σ y * z ^ 2) :
    |∫ y, f z y ∂μ - ∫ y, f 0 y ∂μ - (∫ y, l y ∂μ) * z
      - ∑ i ∈ Finset.range 11, (∫ y, f (node 10 i) y ∂μ) * w i z| ≤ K * A * z ^ 2 := by
  have hsum : Integrable (fun y => ∑ i ∈ Finset.range 11, f (node 10 i) y * w i z) μ :=
    integrable_finsetSum _ fun i _ => (hf _).mul_const _
  have i1 : Integrable (fun y => f z y - f 0 y) μ := (hf z).sub (hf 0)
  have i2 : Integrable (fun y => f z y - f 0 y - l y * z) μ := i1.sub (hl.mul_const z)
  have key : ∫ y, (f z y - f 0 y - l y * z
      - ∑ i ∈ Finset.range 11, f (node 10 i) y * w i z) ∂μ
      = ∫ y, f z y ∂μ - ∫ y, f 0 y ∂μ - (∫ y, l y ∂μ) * z
        - ∑ i ∈ Finset.range 11, (∫ y, f (node 10 i) y ∂μ) * w i z := by
    rw [integral_sub i2 hsum, integral_sub i1 (hl.mul_const z), integral_sub (hf z) (hf 0),
      integral_mul_const, integral_finsetSum _ fun i _ => (hf _).mul_const _]
    simp only [integral_mul_const]
  rw [← key, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hσ.const_mul K).mul_const (z ^ 2)) hb).trans ?_
  rw [integral_mul_const, integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hK) (sq_nonneg z)

end interp

lemma abs_single_le (i j : Fin d) : |(Pi.single i (1 : ℝ) : Fin d → ℝ) j| ≤ 1 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **Interpolation of the risk along a line of targets.** -/
theorem avg_interp {C₁ C₂ : ℝ} {n₀ : ℕ} (hG : GramMoments p d C₁ C₂ n₀) (hdm : d ≤ m)
    (hdp : d ≤ p) :
    ∃ (w : ℕ → ℝ → ℝ) (C₀ : ℝ), 0 ≤ C₀ ∧
      (∀ i ∈ Finset.range 11, ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C₀ * z ^ 2) ∧
      (∀ q : Polynomial ℝ, q.natDegree ≤ 10 → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
        + ∑ i ∈ Finset.range 11, q.eval (node 10 i) * w i z) ∧
      ∃ n₁, ∀ μ₀ > 0, ∀ B ≥ (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ (t : Vec m p → Vec m p),
        (∀ x, IsBest (lowRank d) x (t x)) → ∀ n ≥ n₁, ∀ v, 0 < v → v ≤ 1 → ∃ L : Fin d → ℝ,
          ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 →
          |lineRisk t μ₀ B n v u z - lineRisk t μ₀ B n v u 0 - (∑ i, u i * L i) * z
              - ∑ i ∈ Finset.range 11, lineRisk t μ₀ B n v u (node 10 i) * w i z|
            ≤ C * √v ^ 7 * z ^ 2 := by
  obtain ⟨w, C₀, hC₀, hw, hwp, hmain⟩ := meanLoss_interp m p d hdm hdp
  obtain ⟨A, hA, n₁, hsize⟩ := size_moment p
  refine ⟨w, C₀, hC₀, hw, hwp, max n₀ n₁, fun μ₀ hμ B hB => ?_⟩
  obtain ⟨C, hC, hloss⟩ := hmain μ₀ hμ B hB
  refine ⟨C * A, by positivity, fun t ht n hn v hv hv1 => ?_⟩
  obtain ⟨hn0, hn1⟩ := max_le_iff.1 hn
  obtain ⟨hsi, hsb⟩ := hsize n hn1
  refine ⟨fun i => ∫ z, linQ t (flatT m p d μ₀) (B • dD m p (Pi.single i (1 : ℝ))) v (gramOf z)
    ∂(rows n p), fun u hub z h0 h1 => ?_⟩
  -- the risk at each target
  let F : (Fin d → ℝ) → ℝ → (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun u z y =>
    meanLoss t (flatT m p d μ₀ + (√v * z) • (B • dD m p u)) v (gramOf y)
  let l : (Fin d → ℝ) → (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun u y =>
    linQ t (flatT m p d μ₀) (B • dD m p u) v (gramOf y)
  have hF : ∀ u z, Integrable (F u z) (rows n p) := fun u z =>
    (expRisk_eq hG hdp ht hn0 (line_rank μ₀ B (√v * z) u) hv).1
  have hFe : ∀ u z, ∫ y, F u z y ∂(rows n p) = lineRisk t μ₀ B n v u z := fun u z =>
    (expRisk_eq hG hdp ht hn0 (line_rank μ₀ B (√v * z) u) hv).2
  have hb : ∀ (u : Fin d → ℝ), (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 → ∀ᵐ y ∂(rows n p),
      |F u z y - F u 0 y - l u y * z - ∑ i ∈ Finset.range 11, F u (node 10 i) y * w i z|
        ≤ C * √v ^ 7 * size (gramOf y) * z ^ 2 := by
    intro u hub z h0 h1
    filter_upwards [hG.unit n hn0] with y hy
    exact hloss t ht _ (gramOf_nonneg y) hy v hv hv1 u hub z h0 h1
  have hL : ∀ (u : Fin d → ℝ), (∀ i, |u i| ≤ 1) → Integrable (l u) (rows n p) := fun u hub =>
    interp_integrable (hF u) hsi (aesm_linQ ht _ _ hv) (hb u hub 1 zero_le_one le_rfl)
  have hlin : ∑ i, u i * ∫ y, l (Pi.single i (1 : ℝ)) y ∂(rows n p) = ∫ y, l u y ∂(rows n p) := by
    have e : ∀ y, l u y = ∑ i, u i * l (Pi.single i (1 : ℝ)) y := fun y =>
      linQ_sum ht hμ B _ hv u
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (hL _ (abs_single_le i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have key := interp_integral (hF u) hsi (hL u hub) (by positivity) hsb (hb u hub z h0 h1)
  simp only [hFe] at key
  rw [← hlin] at key
  refine key.trans (le_of_eq ?_)
  ring

end JepaIsotropy

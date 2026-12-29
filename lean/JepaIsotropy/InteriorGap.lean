import JepaIsotropy.InteriorTools

/-!
# The flat spectrum beats every other spectrum (Lemma C.4, the deterministic step)

`gap_core` combines the expansion of Lemma C.3 with the interpolation of the risk along lines
through the flat target.
-/

namespace JepaIsotropy

open Finset

/-- Taylor expansion of `1 / (μ + x)²` to second order. -/
lemma inv_sq_taylor {μ x : ℝ} (hμ : 0 < μ) (hx : |x| ≤ μ / 2) :
    |((μ + x) ^ 2)⁻¹ - (μ⁻¹ ^ 2 - 2 * μ⁻¹ ^ 3 * x + 3 * μ⁻¹ ^ 4 * x ^ 2)|
      ≤ 22 * μ⁻¹ ^ 5 * |x| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : 0 < μ + x := by linarith
  have e : ((μ + x) ^ 2)⁻¹ - (μ⁻¹ ^ 2 - 2 * μ⁻¹ ^ 3 * x + 3 * μ⁻¹ ^ 4 * x ^ 2)
      = -(x ^ 3 * ((4 * μ + 3 * x) / (μ ^ 4 * (μ + x) ^ 2))) := by
    field_simp; ring
  rw [e, abs_neg, abs_mul, abs_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
  have e2 : 22 * μ⁻¹ ^ 5 * (μ ^ 4 * (μ + x) ^ 2) = 22 * μ⁻¹ * (μ + x) ^ 2 := by
    field_simp
  rw [e2]
  have h4 : (μ / 2) ^ 2 ≤ (μ + x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc 4 * μ + 3 * x ≤ 22 * μ⁻¹ * (μ / 2) ^ 2 := by
        have : 22 * μ⁻¹ * (μ / 2) ^ 2 = 11 / 2 * μ := by field_simp; ring
        rw [this]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- A function close to a quadratic at the nodes has the quadratic coefficient of that quadratic. -/
lemma interp_core {w : ℕ → ℝ → ℝ} {C₀ : ℝ} {g : ℝ → ℝ} {A q₁ q₂ η ζ L z : ℝ}
    (hw : ∀ i ∈ range 11, |w i z| ≤ C₀ * z ^ 2)
    (hwp : ∀ q : Polynomial ℝ, q.natDegree ≤ 10 → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
        + ∑ i ∈ range 11, q.eval (node 10 i) * w i z)
    (hg : ∀ z, 0 ≤ z → z ≤ 1 → |g z - (A + q₁ * z + q₂ * z ^ 2)| ≤ η)
    (hz : |g z - g 0 - L * z - ∑ i ∈ range 11, g (node 10 i) * w i z| ≤ ζ * z ^ 2) :
    |g z - g 0 - L * z - q₂ * z ^ 2| ≤ (ζ + 11 * C₀ * η) * z ^ 2 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hg 0 le_rfl zero_le_one)
  have h1 := hwp (Polynomial.C A + Polynomial.C q₁ * Polynomial.X
    + Polynomial.C q₂ * Polynomial.X ^ 2) (by compute_degree!) z
  have c0 : (Polynomial.C A + Polynomial.C q₁ * Polynomial.X
    + Polynomial.C q₂ * Polynomial.X ^ 2).coeff 0 = A := by simp
  have c1 : (Polynomial.C A + Polynomial.C q₁ * Polynomial.X
    + Polynomial.C q₂ * Polynomial.X ^ 2).coeff 1 = q₁ := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
  rw [c0, c1] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at h1
  have h2 : |∑ i ∈ range 11, (g (node 10 i)
      - (A + q₁ * node 10 i + q₂ * node 10 i ^ 2)) * w i z| ≤ 11 * C₀ * η * z ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ range 11, η * (C₀ * z ^ 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [abs_mul]
          obtain ⟨n0, n1⟩ := node_mem (D := 10) hi
          exact mul_le_mul (hg _ n0 n1) (hw i hi) (abs_nonneg _) hη
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h3 : ∑ i ∈ range 11, (g (node 10 i) - (A + q₁ * node 10 i + q₂ * node 10 i ^ 2)) * w i z
      = ∑ i ∈ range 11, g (node 10 i) * w i z - q₂ * z ^ 2 := by
    simp only [sub_mul, sum_sub_distrib]
    linarith
  rw [h3] at h2
  have e : g z - g 0 - L * z - q₂ * z ^ 2
      = (g z - g 0 - L * z - ∑ i ∈ range 11, g (node 10 i) * w i z)
        + (∑ i ∈ range 11, g (node 10 i) * w i z - q₂ * z ^ 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hz h2).trans (le_of_eq ?_))
  ring

/-- The final comparison near the flat spectrum. -/
lemma near_arith {ℓ q₁ q₂ ε μ θ η Δ z S : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hεμ : ε ≤ μ / 2)
    (hz : 0 < z) (hℓ : |ℓ - q₁| ≤ θ + 2 * η) (hθ : 0 ≤ θ + 2 * η)
    (hS : S * z = -(ε * z ^ 2 / (2 * μ))) (hΔ : |Δ - ℓ * S * z - q₂ * z ^ 2| ≤ θ * z ^ 2)
    (hmain : 2 * θ + 2 * η < q₂ - q₁ * (ε / (2 * μ))) : 0 < Δ := by
  have h1 := (abs_le.1 hΔ).1
  have h2 := (abs_le.1 hℓ).2
  have h3 : ε / (2 * μ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : 0 < ε / (2 * μ) := by positivity
  have e : ℓ * S * z = -(ℓ * (ε / (2 * μ))) * z ^ 2 := by
    rw [mul_assoc, hS]; ring
  rw [e] at h1
  have h5 : (ℓ - q₁) * (ε / (2 * μ)) ≤ (θ + 2 * η) * (1 / 4) :=
    (mul_le_mul_of_nonneg_right h2 h4.le).trans (mul_le_mul_of_nonneg_left h3 hθ)
  have h6 : 0 < q₂ - ℓ * (ε / (2 * μ)) - θ := by nlinarith
  have h7 := mul_pos h6 (pow_pos hz 2)
  nlinarith

lemma main_arith {C₀ K₁ K₂ G c μ B r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hc : 0 ≤ c) (hBig : (22 * C₀ + 2) * K₁ + 1 < c * μ⁻¹ ^ 4 * B ^ 2)
    (hsmall : (2 * K₂ + (22 * C₀ + 2) * G) * r ≤ 1) :
    2 * (K₂ * r ^ 7 + 11 * C₀ * (K₁ * r ^ 6 + G * r ^ 7)) + 2 * (K₁ * r ^ 6 + G * r ^ 7)
      < 3 * r ^ 4 * c * μ⁻¹ ^ 4 * (B * r) ^ 2 * 1
        - (-2 * r ^ 4 * c * μ⁻¹ ^ 3 * (B * r)) * (B * r / (2 * μ)) := by
  have e1 : 3 * r ^ 4 * c * μ⁻¹ ^ 4 * (B * r) ^ 2 * 1
      - (-2 * r ^ 4 * c * μ⁻¹ ^ 3 * (B * r)) * (B * r / (2 * μ))
      = 4 * (c * μ⁻¹ ^ 4 * B ^ 2 * r ^ 6) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  have e2 : 2 * (K₂ * r ^ 7 + 11 * C₀ * (K₁ * r ^ 6 + G * r ^ 7)) + 2 * (K₁ * r ^ 6 + G * r ^ 7)
      = (22 * C₀ + 2) * K₁ * r ^ 6 + (2 * K₂ + (22 * C₀ + 2) * G) * r * r ^ 6 := by ring
  rw [e1, e2]
  have h8 : 0 < r ^ 6 := by positivity
  have h9 := mul_le_mul_of_nonneg_right hsmall h8.le
  have h6 := mul_lt_mul_of_pos_right hBig h8
  have h10 : 0 ≤ c * μ⁻¹ ^ 4 * B ^ 2 * r ^ 6 := by positivity
  linarith

variable {d : ℕ}

/-- The risk along a line is close to a quadratic, by Lemma C.3. -/
lemma line_quadratic {R : (Fin d → ℝ) → ℝ} {μ c M A K₁ r B s₀ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hB : 0 < B) (hBr : B * r ≤ μ / 2) (hs : s₀ ≤ μ ^ 2 / 4) (hc : 0 ≤ c) (hcM : c ≤ M)
    (hexp : ∀ l : Fin d → ℝ, (∀ i, s₀ ≤ l i) →
      |R l - A - (r ^ 2) ^ 2 * c * ∑ i, (l i)⁻¹| ≤ K₁ * r ^ 6)
    {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    |R (fun i => (μ + r * z * B * u i) ^ 2)
        - (A + r ^ 4 * c * (d * μ⁻¹ ^ 2) + (-2 * r ^ 4 * c * μ⁻¹ ^ 3 * (B * r) * ∑ i, u i) * z
          + (3 * r ^ 4 * c * μ⁻¹ ^ 4 * (B * r) ^ 2 * ∑ i, u i ^ 2) * z ^ 2)|
      ≤ K₁ * r ^ 6 + M * (d * (22 * μ⁻¹ ^ 5 * B ^ 3)) * r ^ 7 := by
  have hx : ∀ i, |r * z * B * u i| ≤ B * r := by
    intro i
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h2 : z * |u i| ≤ 1 := by nlinarith [hu i, abs_nonneg (u i)]
    calc r * z * B * |u i| = (B * r) * (z * |u i|) := by ring
      _ ≤ (B * r) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_one _
  have hsp : ∀ i, s₀ ≤ (μ + r * z * B * u i) ^ 2 := by
    intro i
    have h2 := (abs_le.1 ((hx i).trans hBr)).1
    have h3 : (μ / 2) ^ 2 ≤ (μ + r * z * B * u i) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [show (μ / 2) ^ 2 = μ ^ 2 / 4 by ring]
  have e1 := hexp _ hsp
  have e2 : |∑ i, ((μ + r * z * B * u i) ^ 2)⁻¹ - (d * μ⁻¹ ^ 2
      - 2 * μ⁻¹ ^ 3 * (B * r) * (∑ i, u i) * z
      + 3 * μ⁻¹ ^ 4 * (B * r) ^ 2 * (∑ i, u i ^ 2) * z ^ 2)|
      ≤ d * (22 * μ⁻¹ ^ 5 * (B * r) ^ 3) := by
    have e3 : ∑ i, ((μ + r * z * B * u i) ^ 2)⁻¹ - (d * μ⁻¹ ^ 2
        - 2 * μ⁻¹ ^ 3 * (B * r) * (∑ i, u i) * z
        + 3 * μ⁻¹ ^ 4 * (B * r) ^ 2 * (∑ i, u i ^ 2) * z ^ 2)
        = ∑ i, (((μ + r * z * B * u i) ^ 2)⁻¹ - (μ⁻¹ ^ 2 - 2 * μ⁻¹ ^ 3 * (r * z * B * u i)
          + 3 * μ⁻¹ ^ 4 * (r * z * B * u i) ^ 2)) := by
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have a1 : ∑ i, 2 * μ⁻¹ ^ 3 * (r * z * B * u i) = 2 * μ⁻¹ ^ 3 * (B * r) * (∑ i, u i) * z := by
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
      have a2 : ∑ i, 3 * μ⁻¹ ^ 4 * (r * z * B * u i) ^ 2
          = 3 * μ⁻¹ ^ 4 * (B * r) ^ 2 * (∑ i, u i ^ 2) * z ^ 2 := by
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
      rw [a1, a2]
    rw [e3]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin d, 22 * μ⁻¹ ^ 5 * (B * r) ^ 3 := sum_le_sum fun i _ =>
          (inv_sq_taylor hμ ((hx i).trans hBr)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx i) 3) (by positivity))
      _ = _ := by simp
  set Y := ∑ i, ((μ + r * z * B * u i) ^ 2)⁻¹
  set q := (d * μ⁻¹ ^ 2 - 2 * μ⁻¹ ^ 3 * (B * r) * (∑ i, u i) * z
      + 3 * μ⁻¹ ^ 4 * (B * r) ^ 2 * (∑ i, u i ^ 2) * z ^ 2)
  have e4 : |(r ^ 2) ^ 2 * c * (Y - q)| ≤ (r ^ 2) ^ 2 * M * (d * (22 * μ⁻¹ ^ 5 * (B * r) ^ 3)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcM (by positivity)) e2 (abs_nonneg _)
      (mul_nonneg (by positivity) (hc.trans hcM))
  have e5 := (abs_add_le _ _).trans (add_le_add e1 e4)
  refine le_trans (le_of_eq ?_) (e5.trans (le_of_eq ?_))
  · congr 1; simp only [q]; ring
  · ring

/-- The gap of the leading term, away from the flat spectrum. -/
lemma far_sum {l : Fin d → ℝ} {μ : ℝ} (hμ : 0 < μ) (hl : ∀ i, 0 < l i)
    (hsum : ∑ i, l i = d * μ ^ 2) :
    μ⁻¹ ^ 4 * ∑ i, (√(l i) - μ) ^ 2 ≤ ∑ i, (l i)⁻¹ - ∑ _i : Fin d, (μ ^ 2)⁻¹ := by
  have h1 : ∑ i, (l i)⁻¹ - ∑ _i : Fin d, (μ ^ 2)⁻¹
      = ∑ i, ((l i)⁻¹ - 2 * (μ ^ 2)⁻¹ + l i * (μ⁻¹ ^ 4)) := by
    have h2 : ∑ i, l i * μ⁻¹ ^ 4 = d * μ ^ 2 * μ⁻¹ ^ 4 := by rw [← sum_mul, hsum]
    rw [sum_add_distrib, sum_sub_distrib, h2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [h1, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hs := Real.sqrt_pos.2 (hl i)
  have e : l i = √(l i) ^ 2 := (Real.sq_sqrt (hl i).le).symm
  set y := √(l i)
  rw [e]
  have h2 : (y ^ 2)⁻¹ - 2 * (μ ^ 2)⁻¹ + y ^ 2 * μ⁻¹ ^ 4
      = μ⁻¹ ^ 4 * (y - μ) ^ 2 * ((y + μ) ^ 2 / y ^ 2) := by
    field_simp; ring
  rw [h2]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [one_le_div (by positivity)]
  exact pow_le_pow_left₀ hs.le (by linarith) 2

/-- **The flat spectrum has strictly smaller risk**, from the two expansions. -/
theorem gap_core (hd : 0 < d) {R : (Fin d → ℝ) → ℝ} {L : Fin d → ℝ} {w : ℕ → ℝ → ℝ}
    {C₀ μ c c₀ M A K₁ K₂ r B s₀ : ℝ} (hC₀ : 0 ≤ C₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hw : ∀ i ∈ range 11, ∀ z, 0 ≤ z → z ≤ 1 → |w i z| ≤ C₀ * z ^ 2)
    (hwp : ∀ q : Polynomial ℝ, q.natDegree ≤ 10 → ∀ z, q.eval z = q.coeff 0 + q.coeff 1 * z
        + ∑ i ∈ range 11, q.eval (node 10 i) * w i z)
    (hμ : 0 < μ) (hr : 0 < r) (hB : 0 < B) (hBr : B * r ≤ μ / 2) (hs0 : 0 < s₀)
    (hs : s₀ ≤ μ ^ 2 / 4) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hcM : c ≤ M)
    (hexp : ∀ l : Fin d → ℝ, (∀ i, s₀ ≤ l i) →
      |R l - A - (r ^ 2) ^ 2 * c * ∑ i, (l i)⁻¹| ≤ K₁ * r ^ 6)
    (hline : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → ∀ z, 0 ≤ z → z ≤ 1 →
      |R (fun i => (μ + r * z * B * u i) ^ 2) - R (fun i => (μ + r * 0 * B * u i) ^ 2)
          - (∑ i, u i * L i) * z
          - ∑ k ∈ range 11, R (fun i => (μ + r * node 10 k * B * u i) ^ 2) * w k z|
        ≤ K₂ * r ^ 7 * z ^ 2)
    (hsym : ∀ i j, L i = L j)
    (hBig : (22 * C₀ + 2) * K₁ + 1 < c₀ * μ⁻¹ ^ 4 * B ^ 2)
    (hsmall : (2 * K₂ + (22 * C₀ + 2) * (M * (d * (22 * μ⁻¹ ^ 5 * B ^ 3)))) * r ≤ 1)
    {l : Fin d → ℝ} (hl : ∀ i, s₀ ≤ l i) (hsum : ∑ i, l i = d * μ ^ 2)
    (hne : l ≠ fun _ => μ ^ 2) : R (fun _ => μ ^ 2) < R l := by
  have hc0 : 0 < c := hc₀.trans_le hc
  have hlp : ∀ i, 0 < l i := fun i => hs0.trans_le (hl i)
  have hBigc : (22 * C₀ + 2) * K₁ + 1 < c * μ⁻¹ ^ 4 * B ^ 2 :=
    hBig.trans_le (by gcongr)
  set N := ∑ i, (√(l i) - μ) ^ 2 with hN
  rcases le_or_gt ((B * r) ^ 2) N with hfar | hnear
  · -- far from the flat spectrum
    have h1 := (abs_le.1 (hexp l hl)).1
    have h2 := (abs_le.1 (hexp (fun _ => μ ^ 2) fun _ => by nlinarith [sq_nonneg μ])).2
    have h3 := far_sum hμ hlp hsum
    have h4 : μ⁻¹ ^ 4 * (B * r) ^ 2 ≤ ∑ i, (l i)⁻¹ - ∑ _i : Fin d, (μ ^ 2)⁻¹ :=
      (mul_le_mul_of_nonneg_left hfar (by positivity)).trans h3
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (r ^ 2) ^ 2 * c)
    have h6 := mul_lt_mul_of_pos_right hBigc (by positivity : 0 < r ^ 6)
    have h7 : 0 ≤ C₀ * K₁ * r ^ 6 := by positivity
    have h8 : 0 < r ^ 6 := by positivity
    have e : (r ^ 2) ^ 2 * c * (μ⁻¹ ^ 4 * (B * r) ^ 2) = c * μ⁻¹ ^ 4 * B ^ 2 * r ^ 6 := by ring
    rw [e, mul_sub] at h5
    nlinarith
  · -- near the flat spectrum
    have hN0 : 0 < N := by
      refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) fun h => hne ?_
      funext i
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (√(l i) - μ)).1 h.symm i (mem_univ i)
      have h2 : √(l i) = μ := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]
      rw [← h2, Real.sq_sqrt (hlp i).le]
    set ρ := √N with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 hN0
    have hρ2 : ρ ^ 2 = N := Real.sq_sqrt hN0.le
    set ε := B * r with hε
    have hε0 : 0 < ε := by positivity
    have hρε : ρ ≤ ε := (Real.sqrt_le_left hε0.le).2 hnear.le
    set z := ρ / ε with hz
    have hz0 : 0 < z := by positivity
    have hz1 : z ≤ 1 := (div_le_one hε0).2 hρε
    have hεz : ε * z = ρ := by rw [hz]; field_simp
    set u : Fin d → ℝ := fun i => (√(l i) - μ) / ρ with hu
    have hu2 : ∑ i, u i ^ 2 = 1 := by
      simp only [hu, div_pow]
      rw [← sum_div, ← hN, hρ2, div_self hN0.ne']
    have hub : ∀ i, |u i| ≤ 1 := by
      intro i
      have h1 : u i ^ 2 ≤ 1 := by
        rw [← hu2]; exact single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have hpt : ∀ i, μ + r * z * B * u i = √(l i) := by
      intro i
      have : r * z * B * u i = (ε * z) * u i := by rw [hε]; ring
      rw [this, hεz]; simp only [hu]; field_simp; ring
    have hlu : (fun i => (μ + r * z * B * u i) ^ 2) = l := by
      funext i; rw [hpt, Real.sq_sqrt (hlp i).le]
    have hfl : ∀ u : Fin d → ℝ, (fun i => (μ + r * 0 * B * u i) ^ 2) = fun _ => μ ^ 2 := by
      intro u; funext i; ring
    -- the constraint fixes the sum of `u`
    have hS : (∑ i, u i) * z = -(ε * z ^ 2 / (2 * μ)) := by
      have h1 : ∑ i, (μ + r * z * B * u i) ^ 2 = d * μ ^ 2 := by
        rw [← hsum]; exact sum_congr rfl fun i _ => congrFun hlu i
      have h2 : ∑ i, (μ + r * z * B * u i) ^ 2
          = d * μ ^ 2 + 2 * μ * (ε * z) * (∑ i, u i) + (ε * z) ^ 2 * ∑ i, u i ^ 2 := by
        rw [mul_sum, mul_sum]
        have : (d : ℝ) * μ ^ 2 = ∑ _i : Fin d, μ ^ 2 := by simp
        rw [this, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [hε]; ring
      rw [h2, hu2] at h1
      have h3 : ε * (2 * μ * z * (∑ i, u i) + ε * z ^ 2) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_left hε0.ne'
      have h5 : (∑ i, u i) * z + ε * z ^ 2 / (2 * μ)
          = (2 * μ * z * (∑ i, u i) + ε * z ^ 2) / (2 * μ) := by field_simp
      rw [h4, zero_div] at h5
      linarith
    -- the common linear coefficient
    set i₀ : Fin d := ⟨0, hd⟩
    set ℓ := L i₀
    set e₁ : Fin d → ℝ := Pi.single i₀ 1 with he₁
    have he : ∀ i, |e₁ i| ≤ 1 := by
      intro i
      by_cases h : i = i₀
      · simp [he₁, h]
      · simp [he₁, h]
    have hLu : ∀ u : Fin d → ℝ, ∑ i, u i * L i = ℓ * ∑ i, u i := by
      intro u
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hsym i i₀, mul_comm]
    have s1 : ∑ i, e₁ i = 1 := by simp [he₁]
    have s2 : ∑ i, e₁ i ^ 2 = 1 := by simp [he₁, Pi.single_apply]
    set η := K₁ * r ^ 6 + M * (d * (22 * μ⁻¹ ^ 5 * B ^ 3)) * r ^ 7 with hη
    have hM : 0 < M := hc0.trans_le hcM
    have hη0 : 0 ≤ η := by positivity
    have q1 := fun z h0 h1 => line_quadratic (R := R) hμ hr hB hBr hs hc0.le hcM hexp he
      (z := z) h0 h1
    have q2 := fun z h0 h1 => line_quadratic (R := R) hμ hr hB hBr hs hc0.le hcM hexp hub
      (z := z) h0 h1
    have t1 := interp_core (g := fun z => R (fun i => (μ + r * z * B * e₁ i) ^ 2))
      (fun i hi => hw i hi 1 zero_le_one le_rfl) hwp q1 (hline e₁ he 1 zero_le_one le_rfl)
    have t2 := interp_core (g := fun z => R (fun i => (μ + r * z * B * u i) ^ 2))
      (fun i hi => hw i hi z hz0.le hz1) hwp q2 (hline u hub z hz0.le hz1)
    have b1 := q1 1 zero_le_one le_rfl
    have b0 := q1 0 le_rfl zero_le_one
    rw [← hη, ← hε, s1, s2] at b1 b0
    beta_reduce at t1 t2
    rw [← hη, ← hε, hLu, s1, s2] at t1
    rw [← hη, ← hε, hLu, hu2, hlu, hfl] at t2
    set θ := K₂ * r ^ 7 + 11 * C₀ * η with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hℓ : |ℓ - (-2 * r ^ 4 * c * μ⁻¹ ^ 3 * ε)| ≤ θ + 2 * η := by
      rw [abs_le] at t1 b1 b0 ⊢
      constructor <;> linarith [t1.1, t1.2, b1.1, b1.2, b0.1, b0.2]
    have hgap : 0 < R l - R (fun _ => μ ^ 2) := by
      refine near_arith hμ hε0 hBr hz0 hℓ (by positivity) hS
        (q₂ := 3 * r ^ 4 * c * μ⁻¹ ^ 4 * ε ^ 2 * 1) t2 ?_
      exact main_arith hμ hr hc0.le hBigc hsmall
    linarith

end JepaIsotropy

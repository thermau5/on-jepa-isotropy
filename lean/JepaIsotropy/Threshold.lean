import JepaIsotropy.FlatSpectrum

/-!
# One threshold for all nonnegative spectra (Appendix C.10.5)

The last step of the proof of Proposition 4.3: Lemmas C.3, C.4 and C.5 together give one `N` such
that for every `n ≥ N` only the flat spectrum minimizes `r_n`.  The three lemmas are hypotheses,
in the form in which the paper's proof uses them.
-/

namespace JepaIsotropy

open Finset Filter Topology

variable {d : ℕ}

/-- The spectra of trace `τ`. -/
def Spectra (d : ℕ) (τ : ℝ) : Set (Fin d → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = τ}

/-- The three lemmas as they enter the proof.  Here `v n = σ² / n`, `k = d (m + p - d)`,
`q = a_⊥ b_⊥`, and `r n l` is the risk `r_n` at the spectrum `l`. -/
structure RegimeInputs (d : ℕ) (τ σ k q : ℝ) (r : ℕ → (Fin d → ℝ) → ℝ) (A c : ℕ → ℝ)
    (C : ℝ) (n₀ : ℕ) : Prop where
  /-- Lemma C.3, with `s` any positive lower bound of the spectrum. -/
  expansion : ∀ n ≥ n₀, ∀ l ∈ Spectra d τ, ∀ s > 0, (∀ i, s ≤ l i) →
    |r n l - A n - (σ ^ 2 / n) ^ 2 * c n * ∑ i, (l i)⁻¹| ≤ C * (σ ^ 2 / n) ^ 3 / s ^ 2
  /-- `c_n → 3 a_⊥ b_⊥`, from Lemma C.2. -/
  c_lim : Tendsto c atTop (𝓝 (3 * q))
  /-- `n A_n → k σ²`. -/
  A_lim : Tendsto (fun n : ℕ => n * A n) atTop (𝓝 (k * σ ^ 2))
  /-- Lemma C.4. -/
  interior : ∀ α, 0 < α → α < τ / d → ∃ N, ∀ n ≥ N, ∀ l ∈ Spectra d τ, (∀ i, α ≤ l i) →
    l ≠ (fun _ => τ / d) → r n (fun _ => τ / d) < r n l
  /-- The lower bound on the noise scale that Lemma C.5 gives (Regime 3). -/
  noise_scale : ∀ L > 0, ∃ δ > 0, ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 1) ∧ ∀ n : ℕ, 0 < n →
    ∀ l ∈ Spectra d τ, (∃ i, l i < L * (σ ^ 2 / n)) → (k + δ) * w n ≤ r n l / (σ ^ 2 / n)

section

variable {τ σ k q C : ℝ} {r : ℕ → (Fin d → ℝ) → ℝ} {A c : ℕ → ℝ} {n₀ : ℕ}

lemma flat_mem (hd : 0 < d) (hτ : 0 < τ) : (fun _ => τ / d) ∈ Spectra d τ := by
  refine ⟨fun _ => by positivity, ?_⟩
  have : (d : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma tendsto_v (σ : ℝ) : Tendsto (fun n : ℕ => σ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

/-- `r_n(T_flat) / v → k`. -/
lemma flat_risk_limit (hd : 0 < d) (hτ : 0 < τ) (hσ : 0 < σ)
    (h : RegimeInputs d τ σ k q r A c C n₀) :
    Tendsto (fun n : ℕ => r n (fun _ => τ / d) / (σ ^ 2 / n)) atTop (𝓝 k) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hf : 0 < τ / d := by positivity
  have hv := tendsto_v σ
  set S : ℝ := ∑ _i : Fin d, (τ / d)⁻¹ with hS
  have h1 : Tendsto (fun n : ℕ => (n * A n) / σ ^ 2 + (σ ^ 2 / n) * (c n * S)) atTop (𝓝 k) := by
    have e1 : Tendsto (fun n : ℕ => (n * A n) / σ ^ 2) atTop (𝓝 (k * σ ^ 2 / σ ^ 2)) :=
      h.A_lim.div_const _
    rw [mul_div_cancel_right₀ _ (by positivity : σ ^ 2 ≠ 0)] at e1
    simpa using e1.add (hv.mul (h.c_lim.mul_const S))
  have h2 : Tendsto (fun n : ℕ => C * (σ ^ 2 / n) ^ 2 / (τ / d) ^ 2) atTop (𝓝 0) := by
    simpa using ((hv.pow 2).const_mul C).div_const ((τ / d) ^ 2)
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h2)
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hvn : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have h3 := h.expansion n hn _ (flat_mem hd hτ) (τ / d) hf fun _ => le_rfl
  rw [← hS] at h3
  have e : n * A n / σ ^ 2 + σ ^ 2 / n * (c n * S) - r n (fun _ => τ / d) / (σ ^ 2 / n)
      = -((r n (fun _ => τ / d) - A n - (σ ^ 2 / n) ^ 2 * c n * S) / (σ ^ 2 / n)) := by
    field_simp
    ring
  rw [Real.dist_eq, e, abs_neg, abs_div, abs_of_pos hvn, div_le_iff₀ hvn]
  refine h3.trans (le_of_eq ?_)
  ring

/-- **Second claim of Proposition 4.3, from Lemmas C.3 to C.5.** -/
theorem one_threshold (hd : 0 < d) (hτ : 0 < τ) (hσ : 0 < σ) (hq : 0 < q)
    (hC : 0 ≤ C) (h : RegimeInputs d τ σ k q r A c C n₀) :
    ∃ N, ∀ n ≥ N, ∀ l ∈ Spectra d τ, l ≠ (fun _ => τ / d) → r n (fun _ => τ / d) < r n l := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the constants `α` and `L`
  set α := τ / (4 * d ^ 2) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < τ / d := by
    rw [hα]
    refine div_lt_div_of_pos_left hτ hd' ?_
    nlinarith
  set L := 2 * C / q + 1 with hL
  have hL0 : 0 < L := by positivity
  have hCL : C / L ≤ q / 2 := by
    rw [div_le_iff₀ hL0, hL]
    have : q / 2 * (2 * C / q + 1) = C + q / 2 := by field_simp
    linarith
  obtain ⟨N₁, h1⟩ := h.interior α hα0 hα1
  obtain ⟨δ, hδ, w, hw, h3⟩ := h.noise_scale L hL0
  have hv := tendsto_v σ
  -- thresholds
  have E1 : ∀ᶠ n in atTop, 2 * q < c n := h.c_lim.eventually_const_lt (by linarith)
  have E2 : ∀ᶠ n : ℕ in atTop, C * d ^ 2 / τ ^ 2 * α * (σ ^ 2 / n) < q / 2 := by
    have h4 : Tendsto (fun n : ℕ => C * d ^ 2 / τ ^ 2 * α * (σ ^ 2 / n)) atTop (𝓝 0) := by
      simpa using hv.const_mul (C * d ^ 2 / τ ^ 2 * α)
    exact h4.eventually_lt_const (by positivity)
  have E3 : ∀ᶠ n : ℕ in atTop, r n (fun _ => τ / d) / (σ ^ 2 / n) < k + δ / 3 :=
    (flat_risk_limit hd hτ hσ h).eventually_lt_const (by linarith)
  have E4 : ∀ᶠ n in atTop, k + δ / 2 < (k + δ) * w n := by
    have h4 : Tendsto (fun n => (k + δ) * w n) atTop (𝓝 (k + δ)) := by
      simpa using hw.const_mul (k + δ)
    exact h4.eventually_const_lt (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and
    ((eventually_ge_atTop N₁).and ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0)))))))
  refine ⟨N, fun n hn l hl hne => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hN n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 e7
  set v : ℝ := σ ^ 2 / n with hvdef
  have hv0 : 0 < v := by positivity
  by_cases hr3 : ∃ i, l i < L * v
  · -- Regime 3
    have h4 := h3 n e7 l hl hr3
    rw [← hvdef] at h4
    have h5 : r n (fun _ => τ / d) / v < r n l / v := by linarith
    exact (div_lt_div_iff_of_pos_right hv0).1 h5
  push Not at hr3
  by_cases hr1 : ∀ i, α ≤ l i
  · exact h1 n e5 l hl hr1 hne
  push Not at hr1
  -- Regime 2, at the smallest eigenvalue
  obtain ⟨i₀, hi₀⟩ := hr1
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ l ⟨i₀, mem_univ _⟩
  set s := l j with hs
  have hsα : s < α := (hj i₀ (mem_univ _)).trans_lt hi₀
  have hsL : L * v ≤ s := hr3 j
  have hs0 : 0 < s := (mul_pos hL0 hv0).trans_le hsL
  have hpos : ∀ i, 0 < l i := fun i => hs0.trans_le (hj i (mem_univ _))
  have x1 := (abs_le.1 (h.expansion n e6 l hl s hs0 fun i => hj i (mem_univ _))).1
  have x2 := (abs_le.1 (h.expansion n e6 _ (flat_mem hd hτ) (τ / d) (by positivity)
    fun _ => le_rfl)).2
  rw [← hvdef] at x1 x2
  have hflat : ∑ _i : Fin d, (τ / d)⁻¹ = d ^ 2 / τ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hflat] at x2
  set S := ∑ i, (l i)⁻¹ with hS
  have hsS : 1 ≤ s * S := by
    have h5 : s⁻¹ ≤ S := Finset.single_le_sum (f := fun i => (l i)⁻¹)
      (fun i _ => (inv_pos.2 (hpos i)).le) (mem_univ j)
    calc (1 : ℝ) = s * s⁻¹ := (mul_inv_cancel₀ hs0.ne').symm
      _ ≤ s * S := mul_le_mul_of_nonneg_left h5 hs0.le
  have hsd : s * (d ^ 2 / τ) ≤ 1 / 4 := by
    have h5 : α * (d ^ 2 / τ) = 1 / 4 := by rw [hα]; field_simp
    rw [← h5]
    exact mul_le_mul_of_nonneg_right hsα.le (by positivity)
  have t1 : C * v / s ≤ q / 2 := by
    refine le_trans ?_ hCL
    rw [div_le_div_iff₀ hs0 hL0]
    nlinarith [mul_le_mul_of_nonneg_left hsL hC]
  have t2 : C * v * s / (τ / d) ^ 2 ≤ C * d ^ 2 / τ ^ 2 * α * v := by
    have h5 : C * v * s / (τ / d) ^ 2 = C * d ^ 2 / τ ^ 2 * v * s := by field_simp
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left hsα.le (by positivity : 0 ≤ C * d ^ 2 / τ ^ 2 * v)
    linarith
  -- multiply the difference by `s / v²`
  have hgap : r n l - r n (fun _ => τ / d)
      ≥ v ^ 2 * c n * (S - d ^ 2 / τ) - C * v ^ 3 / s ^ 2 - C * v ^ 3 / (τ / d) ^ 2 := by
    linarith
  have hmul : (v ^ 2 * c n * (S - d ^ 2 / τ) - C * v ^ 3 / s ^ 2 - C * v ^ 3 / (τ / d) ^ 2)
      * (s / v ^ 2) = c n * (s * S - s * (d ^ 2 / τ)) - C * v / s - C * v * s / (τ / d) ^ 2 := by
    field_simp
  have hbig : 0 < c n * (s * S - s * (d ^ 2 / τ)) - C * v / s - C * v * s / (τ / d) ^ 2 := by
    have h6 : 2 * q * (3 / 4) ≤ c n * (s * S - s * (d ^ 2 / τ)) :=
      mul_le_mul e1.le (by linarith) (by norm_num) (by linarith)
    linarith
  rw [← hmul] at hbig
  have := (mul_pos_iff_of_pos_right (by positivity : 0 < s / v ^ 2)).1 hbig
  linarith

/-- **The gap above the isotropic minimum at rank `d`**: `n² (r_n(l) - r_n(flat))` tends to
`3 a_⊥ b_⊥ σ⁴ (∑ 1/λ_i - d²/τ)`. -/
theorem gap_limit (hd : 0 < d) (hτ : 0 < τ) (h : RegimeInputs d τ σ k q r A c C n₀)
    {l : Fin d → ℝ} (hl : l ∈ Spectra d τ) (hpos : ∀ i, 0 < l i) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n l - r n (fun _ => τ / d))) atTop
      (𝓝 (3 * q * σ ^ 4 * (∑ i, (l i)⁻¹ - d ^ 2 / τ))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ l ⟨⟨0, hd⟩, mem_univ _⟩
  have hflat : ∑ _i : Fin d, (τ / d)⁻¹ = d ^ 2 / τ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set S := ∑ i, (l i)⁻¹ with hS
  have h1 : Tendsto (fun n : ℕ => c n * (σ ^ 4 * (S - d ^ 2 / τ))) atTop
      (𝓝 (3 * q * σ ^ 4 * (S - d ^ 2 / τ))) := by
    simpa [mul_assoc] using h.c_lim.mul_const (σ ^ 4 * (S - d ^ 2 / τ))
  have h2 : Tendsto (fun n : ℕ => (C * σ ^ 4 / (l j) ^ 2 + C * σ ^ 4 / (τ / d) ^ 2)
      * (σ ^ 2 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_v σ).const_mul (C * σ ^ 4 / (l j) ^ 2 + C * σ ^ 4 / (τ / d) ^ 2)
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h2)
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have x1 := h.expansion n hn l hl (l j) (hpos j) fun i => hj i (mem_univ _)
  have x2 := h.expansion n hn _ (flat_mem hd hτ) (τ / d) (by positivity) fun _ => le_rfl
  rw [hflat] at x2
  rw [← hS] at x1
  set a := r n l - A n - (σ ^ 2 / n) ^ 2 * c n * S with ha
  set b := r n (fun _ => τ / d) - A n - (σ ^ 2 / n) ^ 2 * c n * (d ^ 2 / τ) with hb
  have e : c n * (σ ^ 4 * (S - d ^ 2 / τ)) - (n : ℝ) ^ 2 * (r n l - r n (fun _ => τ / d))
      = (n : ℝ) ^ 2 * (b - a) := by
    rw [ha, hb]
    field_simp
    ring
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  calc (n : ℝ) ^ 2 * |b - a|
      ≤ (n : ℝ) ^ 2 * (C * (σ ^ 2 / n) ^ 3 / (τ / d) ^ 2 + C * (σ ^ 2 / n) ^ 3 / (l j) ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_sub b a).trans (add_le_add x2 x1)) (by positivity)
    _ = _ := by
        have := hpos j
        field_simp
        ring

end

end JepaIsotropy

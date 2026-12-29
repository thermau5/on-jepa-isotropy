import JepaIsotropy.Risk
import JepaIsotropy.OpNorm
import JepaIsotropy.Optimality

/-!
# Excess risk of the ERM, Proposition 3.12 and the oracle inequality

In whitened coordinates the ERM is `[S]_r G` with `S = T̂ G` and `G = F̂^{1/2}`
(Lemma A.9 (i)).  The first part bounds `‖[S]_r G - T‖_F²`.  The second part turns these bounds
into statements about the risk.
-/

namespace JepaIsotropy

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m p : ℕ}

/-! ### Tools -/

/-- `‖A P‖_F² ≤ r ‖A P‖²` for a projection `P` of trace at most `r`. -/
lemma frobSq_mul_proj_le (A : Matrix (Fin m) (Fin p) ℝ) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsProj P) {r : ℕ} (hr : P.trace ≤ r) : frobSq (A * P) ≤ r * ‖A * P‖ ^ 2 := by
  have h1 : frobSq (A * P) = frobSq (A * P * P) := by rw [Matrix.mul_assoc, hP.idem]
  rw [h1, frobSq_mul_proj _ hP, norm_eq_sing_zero, sing_sq]
  refine (kyFan hP hr).trans ?_
  have hcard : ∑ i : Fin p, (if (i : ℕ) < r then (1 : ℝ) else 0) ≤ r := by
    rw [Finset.sum_boole, card_filter_lt]
    exact_mod_cast min_le_left r p
  calc ∑ i : Fin p, (if (i : ℕ) < r then lam (A * P) i else 0)
      ≤ ∑ i : Fin p, (if (i : ℕ) < r then (1 : ℝ) else 0) * lam (A * P) 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · simpa using lam_antitone (A * P) (Nat.zero_le (i : ℕ))
        · simp
    _ ≤ r * lam (A * P) 0 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hcard (lam_nonneg _ _)

/-- Eigenvalues below the rank are positive. -/
lemma lam_pos_of_lt_rank {T : Matrix (Fin m) (Fin p) ℝ} {i : ℕ} (hi : i < T.rank) :
    0 < lam T i := by
  refine lt_of_le_of_ne (lam_nonneg T i) fun h0 => ?_
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  have h1 : ‖T * (1 - topProj V i)‖ ≤ 0 := by
    refine (norm_mul_compl_le hV i).trans ?_
    rw [sing, ← h0, Real.sqrt_zero]
  have h2 : T * (1 - topProj V i) = 0 := norm_le_zero_iff.1 h1
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
  have h3 := rank_trunc_le T V i
  rw [trunc, ← h2] at h3
  omega

/-- The projection `Π` onto the column space of `[S]_r`: it has trace at most `r` and
`Π S = [S]_r`. -/
lemma exists_leftProj {S : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (h : IsRightSVD S V) (r : ℕ) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, IsProj Q ∧ Q.trace ≤ r ∧ Q * S = trunc S V r := by
  have key : ∀ k, k ≤ S.rank → ∃ Q : Matrix (Fin m) (Fin m) ℝ,
      IsProj Q ∧ Q.trace ≤ k ∧ Q * S = trunc S V k := by
    intro k hk
    have hpos : ∀ i < k, 0 < lam S i := fun i hi => lam_pos_of_lt_rank (by omega)
    refine ⟨S * pinv S V k, left_isProj h hpos, ?_, left_mul h hpos⟩
    rw [Matrix.trace_mul_comm, pinv_mul h hpos, trace_topProj h.orth]
    exact_mod_cast min_le_left k p
  rcases le_total r S.rank with hr | hr
  · exact key r hr
  · obtain ⟨Q, h1, h2, h3⟩ := key S.rank le_rfl
    refine ⟨Q, h1, h2.trans (by exact_mod_cast hr), ?_⟩
    rw [h3, trunc, trunc, mul_topProj_of_rank_le h le_rfl, mul_topProj_of_rank_le h hr]

/-- The projection onto the row space of `N`, written as `Nᵀ L`. -/
lemma exists_rowProj (N : Matrix (Fin m) (Fin p) ℝ) :
    ∃ (P : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin m) (Fin p) ℝ),
      IsProj P ∧ P.trace = N.rank ∧ N * P = N ∧ P = Nᵀ * L := by
  obtain ⟨W, hW⟩ := exists_isRightSVD N
  have hpos : ∀ i < N.rank, 0 < lam N i := fun i hi => lam_pos_of_lt_rank hi
  have hP := topProj_isProj hW.orth N.rank
  refine ⟨topProj W N.rank, (pinv N W N.rank)ᵀ, hP, ?_, mul_topProj_of_rank_le hW le_rfl, ?_⟩
  · rw [trace_topProj hW.orth, min_eq_left]
    simpa using N.rank_le_width
  · rw [← Matrix.transpose_mul, pinv_mul hW hpos, hP.symm]

/-- `|√f - 1| ≤ |f - 1|` for operators: `‖G - 1‖ ≤ ‖G² - 1‖` when `G ⪰ 0`. -/
lemma norm_root_sub_one_le {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) : ‖G - 1‖ ≤ ‖G * G - 1‖ := by
  refine opNorm_le (norm_nonneg _) fun x => le_trans ?_ (nsq_mulVec_le _ x)
  set y := (G - 1) *ᵥ x with hy
  have h1 : (G * G - 1) *ᵥ x = G *ᵥ y + y := by
    rw [hy, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    noncomm_ring
  have h2 : nsq (G *ᵥ y + y) = nsq (G *ᵥ y) + 2 * (y ⬝ᵥ (G *ᵥ y)) + nsq y := by
    simp only [nsq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  linarith [hG y, nsq_nonneg (G *ᵥ y)]

/-! ### Bounds in whitened coordinates -/

section Whitened

variable {T That : Matrix (Fin m) (Fin p) ℝ} {G V Vh : Matrix (Fin p) (Fin p) ℝ} {ρ ε : ℝ}

/-- `‖T̂ F̂^a - T‖ ≤ (ρ + 2 ε) ‖T‖` for any `A` with `‖A - 1‖ ≤ ε`. -/
lemma norm_noise_le {A : Matrix (Fin p) (Fin p) ℝ} (hρ1 : ρ ≤ 1)
    (hρ : ‖That - T‖ ≤ ρ * ‖T‖) (hA : ‖A - 1‖ ≤ ε) :
    ‖That * A - T‖ ≤ (ρ + 2 * ε) * ‖T‖ := by
  have h1 : That * A - T = (That - T) + That * (A - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  have h2 : ‖That‖ ≤ 2 * ‖T‖ := by
    have := norm_add_le (That - T) T
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg T]
  have h3 : ‖That * (A - 1)‖ ≤ 2 * ‖T‖ * ε :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h2 hA (norm_nonneg _) (by positivity))
  rw [h1]
  linarith [norm_add_le (That - T) (That * (A - 1))]

/-- **Lemma A.9 (ii).** -/
theorem erm_whitening_noise (hG : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x))
    (hρ1 : ρ ≤ 1) (hρ : ‖That - T‖ ≤ ρ * ‖T‖) (hε : ‖G * G - 1‖ ≤ ε) :
    ‖That * G - T‖ ≤ (ρ + 2 * ε) * ‖T‖ :=
  norm_noise_le hρ1 hρ ((norm_root_sub_one_le hG).trans hε)

/-- Proposition 3.12 in whitened coordinates. -/
theorem whitened_postSaturation {d : ℕ}
    (hG : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (hρ1 : ρ ≤ 1)
    (hρ : ‖That - T‖ ≤ ρ * ‖T‖) (hε : ‖G * G - 1‖ ≤ ε) (hr : T.rank ≤ d)
    (hVh : IsRightSVD (That * G) Vh) :
    frobSq (trunc (That * G) Vh d * G - T) ≤ 5 * d * ((ρ + 2 * ε) * ‖T‖) ^ 2 := by
  obtain ⟨Q, hQ, hQt, hQS⟩ := exists_leftProj hVh d
  set S := That * G with hS
  set η := (ρ + 2 * ε) * ‖T‖ with hη
  have hS1 : ‖S - T‖ ≤ η := erm_whitening_noise hG hρ1 hρ hε
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hS1
  have hF : ‖That * (G * G) - T‖ ≤ η := norm_noise_le hρ1 hρ hε
  -- the part of `T` outside the range of the projection
  have hout : ‖(1 - Q) * T‖ ≤ 2 * η := by
    have e1 : (1 - Q) * T = (1 - Q) * (T - S) + S * (1 - topProj Vh d) := by
      have : (1 - Q) * S = S * (1 - topProj Vh d) := by
        rw [Matrix.sub_mul, Matrix.one_mul, hQS, trunc, Matrix.mul_sub, Matrix.mul_one]
      rw [← this, Matrix.mul_sub]
      abel
    have h1 : ‖(1 - Q) * (T - S)‖ ≤ η := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [norm_sub_rev T S]
      nlinarith [hQ.compl.norm_le_one, norm_nonneg (1 - Q), norm_nonneg (S - T)]
    have h2 : ‖S * (1 - topProj Vh d)‖ ≤ η :=
      (norm_mul_compl_le hVh d).trans ((sing_le_norm_sub hr).trans hS1)
    rw [e1]
    linarith [norm_add_le ((1 - Q) * (T - S)) (S * (1 - topProj Vh d))]
  set E := trunc S Vh d * G - T with hE
  have hQE : Q * E = Q * (That * (G * G) - T) := by
    rw [hE, ← hQS, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc Q (Q * S),
      ← Matrix.mul_assoc Q Q, hQ.idem, hS]
    simp only [Matrix.mul_assoc]
  have hQcE : (1 - Q) * E = -((1 - Q) * T) := by
    have : (1 - Q) * (Q * S * G) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul 1 Q Q, Matrix.one_mul, hQ.idem,
        sub_self, Matrix.zero_mul, Matrix.zero_mul]
    rw [hE, ← hQS, Matrix.mul_sub, this, zero_sub]
  have hsplit : frobSq E = frobSq (Q * E) + frobSq ((1 - Q) * E) := by
    have h := frobSq_split Eᵀ hQ
    rw [frobSq_transpose] at h
    rw [h, ← frobSq_transpose (Q * E), ← frobSq_transpose ((1 - Q) * E), Matrix.transpose_mul,
      Matrix.transpose_mul, hQ.symm, hQ.compl.symm]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- both parts have rank at most `d`
  have hb1 : frobSq (Q * E) ≤ d * η ^ 2 := by
    have h := frobSq_mul_proj_le (That * (G * G) - T)ᵀ hQ hQt
    have e : (That * (G * G) - T)ᵀ * Q = (Q * E)ᵀ := by
      rw [hQE, Matrix.transpose_mul, hQ.symm]
    rw [e, frobSq_transpose, norm_transpose] at h
    refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hd0)
    rw [hQE]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    nlinarith [hQ.norm_le_one, norm_nonneg Q, norm_nonneg (That * (G * G) - T)]
  have hb2 : frobSq ((1 - Q) * E) ≤ d * (2 * η) ^ 2 := by
    obtain ⟨W, hW⟩ := exists_isRightSVD T
    have h := frobSq_mul_proj_le ((1 - Q) * T) (topProj_isProj hW.orth d)
      (r := d) (by rw [trace_topProj hW.orth]; exact_mod_cast min_le_left d p)
    rw [Matrix.mul_assoc, mul_topProj_of_rank_le hW hr] at h
    rw [hQcE, frobSq_neg]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hout 2) hd0)
  rw [hsplit]
  nlinarith

/-- Lemma 3.11 in whitened coordinates. -/
theorem whitened_excess {r : ℕ} (hs : Gᵀ = G)
    (hG : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (hρ1 : ρ ≤ 1) (hε2 : ε ≤ 1 / 2)
    (hρ : ‖That - T‖ ≤ ρ * ‖T‖) (hε : ‖G * G - 1‖ ≤ ε)
    (hV : IsRightSVD T V) (hVh : IsRightSVD (That * G) Vh) :
    frobSq (trunc (That * G) Vh r * G - T) - tail T r
      ≤ r * ‖T‖ ^ 2 * ((ρ + 4 * ε) ^ 2 + (sinTheta V Vh r + ε) ^ 2) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  set S := That * G with hS
  set Q := topProj Vh r with hQd
  have hQ : IsProj Q := topProj_isProj hVh.orth r
  obtain ⟨P, L, hP, hPt, hNP, hPL⟩ := exists_rowProj (Q * G)
  set K := Q * L with hK
  have hPK : P = G * K := by
    rw [hPL, Matrix.transpose_mul, hs, hQ.symm, Matrix.mul_assoc]
  have hQK : Q * K = K := by rw [hK, ← Matrix.mul_assoc, hQ.idem]
  have hPr : P.trace ≤ r := by
    rw [hPt]
    exact_mod_cast (Matrix.rank_mul_le_left _ _).trans (rank_topProj_le Vh r)
  set C := trunc S Vh r * G with hC
  have hCP : C * P = C := by
    rw [hC, trunc, Matrix.mul_assoc S, Matrix.mul_assoc S, hNP]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- split into coefficient estimation and subspace selection
  have hsplit : frobSq (C - T) = frobSq ((C - T) * P) + frobSq (T * (1 - P)) := by
    rw [frobSq_split (C - T) hP]
    have : (C - T) * (1 - P) = -(T * (1 - P)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub C, Matrix.mul_one, hCP, sub_self, zero_sub]
    rw [this, frobSq_neg]
  -- coefficient estimation
  have hGn : ‖G‖ ^ 2 ≤ 1 + ε := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self G
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs] at h1
    have h2 := norm_add_le (G * G - 1) (1 : Matrix (Fin p) (Fin p) ℝ)
    rw [sub_add_cancel, h1] at h2
    have h3 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 :=
      IsProj.norm_le_one ⟨Matrix.transpose_one, Matrix.mul_one _⟩
    nlinarith
  have hKn : ‖K‖ ^ 2 ≤ 2 := by
    have h1 : ‖K‖ ≤ √2 := by
      refine opNorm_le (Real.sqrt_nonneg 2) fun x => ?_
      rw [Real.sq_sqrt (by norm_num)]
      set w := K *ᵥ x with hw
      have h2 : nsq (G *ᵥ w) ≤ nsq x := by
        rw [hw, Matrix.mulVec_mulVec, ← hPK]
        refine (nsq_mulVec_le P x).trans ?_
        have : ‖P‖ ^ 2 ≤ 1 := by nlinarith [hP.norm_le_one, norm_nonneg P]
        nlinarith [nsq_nonneg x]
      have h3 : nsq (G *ᵥ w) = nsq w + w ⬝ᵥ ((G * G - 1) *ᵥ w) := by
        rw [nsq_mulVec, gram, hs, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
          nsq_eq_dot]
        ring
      have h4 : -(ε * nsq w) ≤ w ⬝ᵥ ((G * G - 1) *ᵥ w) := by
        have hcs : (w ⬝ᵥ ((G * G - 1) *ᵥ w)) ^ 2 ≤ nsq w * nsq ((G * G - 1) *ᵥ w) := by
          simpa [dotProduct, nsq] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w ((G * G - 1) *ᵥ w)
        have h5 : nsq ((G * G - 1) *ᵥ w) ≤ ε ^ 2 * nsq w :=
          (nsq_mulVec_le _ w).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hε 2) (nsq_nonneg w))
        have h6 : (w ⬝ᵥ ((G * G - 1) *ᵥ w)) ^ 2 ≤ (ε * nsq w) ^ 2 := by
          nlinarith [nsq_nonneg w]
        exact (abs_le.1 (abs_le_of_sq_le_sq h6 (mul_nonneg hε0 (nsq_nonneg w)))).1
      nlinarith [nsq_nonneg w]
    have h2 := pow_le_pow_left₀ (norm_nonneg K) h1 2
    rwa [Real.sq_sqrt (by norm_num)] at h2
  have hGK : ‖G‖ * ‖K‖ ≤ 2 := by
    have h1 : (‖G‖ * ‖K‖) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg ‖G‖, sq_nonneg ‖K‖]
    exact (abs_le_of_sq_le_sq' h1 (by norm_num)).2
  have hcoef : ‖(C - T) * P‖ ≤ (ρ + 4 * ε) * ‖T‖ := by
    have e1 : (C - T) * P = (That - T) * P + That * G * Q * (G * G - 1) * K := by
      have e2 : C * P = That * G * Q * (G * G) * K := by
        rw [hC, trunc, hPK]
        simp only [hS, hQd, Matrix.mul_assoc]
      have e3 : That * G * Q * K = That * P := by
        rw [Matrix.mul_assoc _ Q K, hQK, Matrix.mul_assoc, ← hPK]
      rw [Matrix.sub_mul, e2, Matrix.mul_sub (That * G * Q), Matrix.sub_mul _ _ K,
        Matrix.mul_one, e3, Matrix.sub_mul]
      abel
    have hTh : ‖That‖ ≤ 2 * ‖T‖ := by
      have := norm_add_le (That - T) T
      rw [sub_add_cancel] at this
      nlinarith [norm_nonneg T]
    have h1 : ‖(That - T) * P‖ ≤ ρ * ‖T‖ := by
      refine le_trans ((Matrix.l2_opNorm_mul _ _).trans ?_) hρ
      nlinarith [hP.norm_le_one, norm_nonneg P, norm_nonneg (That - T)]
    have h2 : ‖That * G * Q * (G * G - 1) * K‖ ≤ 4 * ε * ‖T‖ := by
      have a1 : ‖That * G * Q‖ ≤ ‖That‖ * ‖G‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        have := Matrix.l2_opNorm_mul That G
        nlinarith [hQ.norm_le_one, norm_nonneg Q, norm_nonneg (That * G)]
      have a2 : ‖That * G * Q * (G * G - 1)‖ ≤ ‖That‖ * ‖G‖ * ε :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul a1 hε (norm_nonneg _) (by positivity))
      calc ‖That * G * Q * (G * G - 1) * K‖ ≤ ‖That‖ * ‖G‖ * ε * ‖K‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg _))
        _ = ‖That‖ * ε * (‖G‖ * ‖K‖) := by ring
        _ ≤ 2 * ‖T‖ * ε * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hTh hε0) hGK (by positivity)
              (by positivity)
        _ = 4 * ε * ‖T‖ := by ring
    rw [e1]
    linarith [norm_add_le ((That - T) * P) (That * G * Q * (G * G - 1) * K)]
  have hpart1 : frobSq ((C - T) * P) ≤ r * ((ρ + 4 * ε) * ‖T‖) ^ 2 :=
    (frobSq_mul_proj_le _ hP hPr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcoef 2) hr0)
  -- subspace selection
  set PV := topProj V r with hPV
  have hPV' : IsProj PV := topProj_isProj hV.orth r
  have hangle : ‖(1 - P) * PV‖ ≤ sinTheta V Vh r + ε := by
    have e0 : P * (G * Q) = G * Q := by
      have := congrArg Matrix.transpose hNP
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, hs, hQ.symm, hP.symm] at this
    have e1 : (1 - P) * PV = (1 - P) * ((1 - Q) * PV) - (1 - P) * (G - 1) * (Q * PV) := by
      have : (1 - P) * (G * Q) = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, e0, sub_self]
      have e2 : (1 - P) * (G - 1) * (Q * PV) = (1 - P) * (G * Q) * PV - (1 - P) * Q * PV := by
        noncomm_ring
      rw [e2, this, Matrix.zero_mul]
      noncomm_ring
    have h1 : ‖(1 - P) * ((1 - Q) * PV)‖ ≤ sinTheta V Vh r := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [sinTheta]
      nlinarith [hP.compl.norm_le_one, norm_nonneg (1 - P), norm_nonneg ((1 - Q) * PV)]
    have h2 : ‖(1 - P) * (G - 1) * (Q * PV)‖ ≤ ε := by
      refine (norm_sandwich hP.compl.norm_le_one ?_).trans
        ((norm_root_sub_one_le hG).trans hε)
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      nlinarith [hQ.norm_le_one, hPV'.norm_le_one, norm_nonneg Q, norm_nonneg PV]
    rw [e1]
    linarith [norm_sub_le ((1 - P) * ((1 - Q) * PV)) ((1 - P) * (G - 1) * (Q * PV))]
  have hselect : frobSq (T * (1 - P)) - tail T r ≤ ‖T‖ ^ 2 * frobSq ((1 - P) * PV) := by
    obtain ⟨w0, w1, -⟩ := proj_weights hV.orth hP.compl
    have h1 : frobSq (T * (1 - P)) = ∑ i : Fin p, (Vᵀ * (1 - P) * V) i i * lam T i := by
      rw [frobSq_mul_proj T hP.compl, trace_mul_gram hV]
    have h2 : frobSq ((1 - P) * PV)
        = ∑ i : Fin p, if (i : ℕ) < r then (Vᵀ * (1 - P) * V) i i else 0 := by
      rw [frobSq_mul_proj _ hPV', gram, hP.compl.symm, hP.compl.idem, hPV, topProj,
        show ∀ D : Matrix (Fin p) (Fin p) ℝ, V * D * Vᵀ * (1 - P) = V * (D * (Vᵀ * (1 - P))) from
          fun D => by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp [Matrix.trace, Matrix.diagonal_mul]
    rw [h1, h2, tail, ← Finset.sum_sub_distrib, Finset.mul_sum, norm_eq_sing_zero, sing_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [sub_zero, mul_comm (lam T 0)]
      exact mul_le_mul_of_nonneg_left (lam_antitone T (Nat.zero_le _)) (w0 i)
    · rw [sing_sq, mul_zero, sub_nonpos]
      nlinarith [w1 i, lam_nonneg T i]
  have hpart2 : frobSq ((1 - P) * PV) ≤ r * (sinTheta V Vh r + ε) ^ 2 :=
    (frobSq_mul_proj_le _ hPV' (by
      rw [hPV, trace_topProj hV.orth]; exact_mod_cast min_le_left r p)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hangle 2) hr0)
  have h5 := mul_le_mul_of_nonneg_left hpart2 (sq_nonneg ‖T‖)
  rw [hsplit]
  nlinarith

/-- The oracle inequality in whitened coordinates.  `g` is the relative gap at rank `r`. -/
theorem whitened_oracle {r : ℕ} (hr : 0 < r) (hs : Gᵀ = G)
    (hG : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (hρ0 : 0 ≤ ρ)
    (hρ : ‖That - T‖ ≤ ρ * ‖T‖) (hε : ‖G * G - 1‖ ≤ ε)
    (hgap : ρ + 4 * ε < relGap r T) (hVh : IsRightSVD (That * G) Vh) :
    frobSq (trunc (That * G) Vh r * G - T) - tail T r
      ≤ 3 * r * ‖T‖ ^ 2 * ((ρ + 4 * ε) / (relGap r T - (ρ + 4 * ε))) ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hg1 : relGap r T ≤ 1 := relGap_le_one T
  obtain ⟨V, hV⟩ := exists_isRightSVD T
  set b := ρ + 4 * ε with hb
  have hb0 : 0 ≤ b := by positivity
  have hT0 : 0 < ‖T‖ := by
    rw [norm_eq_sing_zero]
    refine lt_of_le_of_ne (sing_nonneg T 0) fun h => ?_
    rw [relGap, ← h, div_zero] at hgap
    linarith
  have hgT : sing T (r - 1) - sing T r = relGap r T * ‖T‖ := by
    rw [relGap, ← norm_eq_sing_zero]
    field_simp
  have hnoise : ‖That * G - T‖ ≤ b * ‖T‖ :=
    (erm_whitening_noise hG (by linarith) hρ hε).trans
      (mul_le_mul_of_nonneg_right (by linarith) hT0.le)
  have hsin : sinTheta V Vh r ≤ b / (relGap r T - b) := by
    have h := wedin hr hV hVh hnoise (by rw [hgT]; exact mul_lt_mul_of_pos_right hgap hT0)
    rwa [hgT, ← sub_mul, mul_div_mul_right _ _ hT0.ne'] at h
  have hmain := whitened_excess (r := r) hs hG (by linarith) (by linarith) hρ hε hV hVh
  refine hmain.trans ?_
  set D := relGap r T - b with hD
  have hD0 : 0 < D := by linarith
  have hD1 : D ≤ 1 := by linarith
  have h1 : b ≤ b / D := by rw [le_div_iff₀ hD0]; nlinarith
  have hq0 : 0 ≤ b / D := by positivity
  have hsin0 : 0 ≤ sinTheta V Vh r := norm_nonneg _
  have h2 : sinTheta V Vh r + ε ≤ 5 / 4 * (b / D) := by
    have : ε ≤ b / 4 := by linarith
    linarith
  have h3 : (sinTheta V Vh r + ε) ^ 2 ≤ (5 / 4 * (b / D)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : b ^ 2 ≤ (b / D) ^ 2 := pow_le_pow_left₀ hb0 h1 2
  have h5 : b ^ 2 + (sinTheta V Vh r + ε) ^ 2 ≤ 3 * (b / D) ^ 2 := by
    nlinarith [sq_nonneg (b / D)]
  calc r * ‖T‖ ^ 2 * (b ^ 2 + (sinTheta V Vh r + ε) ^ 2)
      ≤ r * ‖T‖ ^ 2 * (3 * (b / D) ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 3 * r * ‖T‖ ^ 2 * (b / D) ^ 2 := by ring

end Whitened

/-! ### Statements about the risk -/

section Risk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Fin m → ℝ} {Z : Ω → Fin p → ℝ}
  {n : ℕ} {Ys : Fin n → Fin m → ℝ} {Zs : Fin n → Fin p → ℝ}
  {R G Vh : Matrix (Fin p) (Fin p) ℝ} {ρ ε : ℝ}

/-- `R = Σ_ZZ^{1/2}` is the symmetric invertible root of the population second moment, and
`G = F̂^{1/2}` is the positive semidefinite root of `F̂ = Σ_ZZ^{1/2} Σ̂_ZZ⁻¹ Σ_ZZ^{1/2}`. -/
structure Roots (μ : Measure Ω) (Z : Ω → Fin p → ℝ) (Zs : Fin n → Fin p → ℝ)
    (R G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  root_symm : Rᵀ = R
  root_det : IsUnit R.det
  root_sq : R * R = moment μ Z Z
  sample_det : IsUnit (moment (empirical n) Zs Zs).det
  half_symm : Gᵀ = G
  half_nonneg : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)
  half_sq : G * G = R * (moment (empirical n) Zs Zs)⁻¹ * R

/-- `T̂ = Σ̂_YZ Σ_ZZ^{-1/2}`. -/
noncomputable def sampleT (Ys : Fin n → Fin m → ℝ) (Zs : Fin n → Fin p → ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  moment (empirical n) Ys Zs * R⁻¹

/-- The ERM `B̂_r = [T̂ F̂^{1/2}]_r F̂^{1/2} Σ_ZZ^{-1/2}` of Lemma A.9 (i). -/
noncomputable def erm (Ys : Fin n → Fin m → ℝ) (Zs : Fin n → Fin p → ℝ)
    (R G Vh : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : Matrix (Fin m) (Fin p) ℝ :=
  trunc (sampleT Ys Zs R * G) Vh r * G * R⁻¹

lemma Roots.half_det (h : Roots μ Z Zs R G) : IsUnit G.det := by
  have h1 : IsUnit (G * G).det := by
    rw [h.half_sq, Matrix.det_mul, Matrix.det_mul]
    exact (h.root_det.mul (Matrix.isUnit_nonsing_inv_det _ h.sample_det)).mul h.root_det
  rw [Matrix.det_mul] at h1
  exact isUnit_of_mul_isUnit_left h1

/-- **Lemma A.9 (i).** `erm` minimizes the empirical risk over maps of rank at most `r`. -/
theorem erm_minimizes (hn : 0 < n) (K : ℕ) (h : Roots μ Z Zs R G)
    (hVh : IsRightSVD (sampleT Ys Zs R * G) Vh) (r : ℕ) :
    (erm Ys Zs R G Vh r).rank ≤ r ∧
      IsMinOn (risk K (empirical n) Ys Zs) {B | B.rank ≤ r} (erm Ys Zs R G Vh r) := by
  have hGd := h.half_det
  set Q := R * G⁻¹ with hQ
  have hQd : IsUnit Q.det := by
    rw [hQ, Matrix.det_mul]
    exact h.root_det.mul (Matrix.isUnit_nonsing_inv_det _ hGd)
  have hQi : Q⁻¹ = G * R⁻¹ := by
    rw [hQ, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hGd]
  have hQt : Qᵀ = G⁻¹ * R := by
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h.half_symm, h.root_symm]
  have hQQ : Q * Qᵀ = moment (empirical n) Zs Zs := by
    have h1 : G⁻¹ * G⁻¹ = R⁻¹ * moment (empirical n) Zs Zs * R⁻¹ := by
      rw [← Matrix.mul_inv_rev, h.half_sq, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ h.sample_det, Matrix.mul_assoc]
    rw [hQt, hQ, show R * G⁻¹ * (G⁻¹ * R) = R * (G⁻¹ * G⁻¹) * R by
      simp only [Matrix.mul_assoc], h1,
      show R * (R⁻¹ * moment (empirical n) Zs Zs * R⁻¹) * R
        = (R * R⁻¹) * moment (empirical n) Zs Zs * (R⁻¹ * R) by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ h.root_det, Matrix.nonsing_inv_mul _ h.root_det, Matrix.one_mul,
      Matrix.mul_one]
  have hW : whitenedOLS (empirical n) Ys Zs Q = sampleT Ys Zs R * G := by
    rw [whitenedOLS, hQt, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hGd, sampleT,
      Matrix.mul_assoc]
  have hB : rrr (whitenedOLS (empirical n) Ys Zs Q) Vh Q r = erm Ys Zs R G Vh r := by
    rw [rrr, hW, hQi, erm, Matrix.mul_assoc]
  rw [← hB]
  exact ⟨rank_rrr_le _ _ _ _, erm_isMinOn hn K Ys Zs hQd hQQ (hW ▸ hVh) r⟩

/-- The oracle risk `R*_K(r)`. -/
noncomputable def oracleRisk (K : ℕ) (μ : Measure Ω) (Y : Ω → Fin m → ℝ) (Z : Ω → Fin p → ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) : ℝ :=
  (mse μ Y Z (ols μ Y Z) + tail (whitenedOLS μ Y Z R) r) / K

lemma Roots.root_mul_transpose (h : Roots μ Z Zs R G) : R * Rᵀ = moment μ Z Z := by
  rw [h.root_symm, h.root_sq]

/-- `oracleRisk` is the least risk over maps of rank at most `r`. -/
theorem oracleRisk_isLeast (K : ℕ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (h : Roots μ Z Zs R G) (r : ℕ) :
    IsLeast (risk K μ Y Z '' {B | B.rank ≤ r}) (oracleRisk K μ Y Z R r) := by
  obtain ⟨⟨B, hB, hBe⟩, hlow⟩ :=
    capacity_decomposition hY hZ h.root_det h.root_mul_transpose r
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨⟨B, hB, by rw [risk, hBe, oracleRisk]⟩, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact div_le_div_of_nonneg_right (hlow ⟨C, hC, rfl⟩) hK

lemma excess_eq (K : ℕ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (h : Roots μ Z Zs R G) (r : ℕ) :
    risk K μ Y Z (erm Ys Zs R G Vh r) - oracleRisk K μ Y Z R r
      = (frobSq (trunc (sampleT Ys Zs R * G) Vh r * G - whitenedOLS μ Y Z R)
          - tail (whitenedOLS μ Y Z R) r) / K := by
  rw [risk, oracleRisk, mse_eq hY hZ h.root_det h.root_mul_transpose, erm, Matrix.mul_assoc _ R⁻¹,
    Matrix.nonsing_inv_mul _ h.root_det, Matrix.mul_one]
  ring

/-- **Lemma 3.11 (excess risk of the learned predictor).** Here `ρ ≥ ρ̂` and `ε ≥ ε̂`. -/
theorem excess_risk_erm {V : Matrix (Fin p) (Fin p) ℝ} (K r : ℕ)
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (h : Roots μ Z Zs R G) (hV : IsRightSVD (whitenedOLS μ Y Z R) V)
    (hVh : IsRightSVD (sampleT Ys Zs R * G) Vh) (hρ1 : ρ ≤ 1) (hε2 : ε ≤ 1 / 2)
    (hρ : ‖sampleT Ys Zs R - whitenedOLS μ Y Z R‖ ≤ ρ * ‖whitenedOLS μ Y Z R‖)
    (hε : ‖R * (moment (empirical n) Zs Zs)⁻¹ * R - 1‖ ≤ ε) :
    risk K μ Y Z (erm Ys Zs R G Vh r) - oracleRisk K μ Y Z R r
      ≤ r * lam (whitenedOLS μ Y Z R) 0 / K
        * ((ρ + 4 * ε) ^ 2 + (sinTheta V Vh r + ε) ^ 2) := by
  rw [← h.half_sq] at hε
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := whitened_excess (r := r) h.half_symm h.half_nonneg hρ1 hε2 hρ hε hV hVh
  rw [norm_eq_sing_zero, sing_sq] at h1
  rw [excess_eq K hY hZ h]
  exact (div_le_div_of_nonneg_right h1 hK).trans_eq (by ring)

/-- **Proposition 3.12 (post-saturation risk decomposition).** -/
theorem postSaturation_risk (K d : ℕ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (h : Roots μ Z Zs R G)
    (hVh : IsRightSVD (sampleT Ys Zs R * G) Vh) (hr : (whitenedOLS μ Y Z R).rank ≤ d)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ‖sampleT Ys Zs R - whitenedOLS μ Y Z R‖ ≤ ρ * ‖whitenedOLS μ Y Z R‖)
    (hε : ‖R * (moment (empirical n) Zs Zs)⁻¹ * R - 1‖ ≤ ε) :
    risk K μ Y Z (erm Ys Zs R G Vh d) ≤ oracleRisk K μ Y Z R d
      + postSaturationGuarantee d K (ρ + 4 * ε) (whitenedOLS μ Y Z R) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  rw [← h.half_sq] at hε
  set T := whitenedOLS μ Y Z R with hT
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := whitened_postSaturation h.half_nonneg hρ1 hρ hε hr hVh
  have htail : 0 ≤ tail T d := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have h2 : 5 * d * ((ρ + 2 * ε) * ‖T‖) ^ 2 ≤ 5 * d * lam T 0 * (ρ + 4 * ε) ^ 2 := by
    rw [mul_pow, norm_eq_sing_zero, sing_sq]
    have h3 : (ρ + 2 * ε) ^ 2 ≤ (ρ + 4 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : 0 ≤ 5 * d * lam T 0 := mul_nonneg (by positivity) (lam_nonneg T 0)
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have h5 := excess_eq (Ys := Ys) (Vh := Vh) K hY hZ h d
  have h6 := div_le_div_of_nonneg_right (show frobSq (trunc (sampleT Ys Zs R * G) Vh d * G - T)
    - tail T d ≤ 5 * d * lam T 0 * (ρ + 4 * ε) ^ 2 by linarith) hK
  rw [← h5] at h6
  have h7 : postSaturationGuarantee d K (ρ + 4 * ε) T = 5 * d * lam T 0 * (ρ + 4 * ε) ^ 2 / K := by
    rw [postSaturationGuarantee]; ring
  rw [h7]
  linarith

/-- **Theorem 3.16 (oracle inequality)**, at every rank `r ≥ 1`. -/
theorem oracle_inequality (K r : ℕ) (hr : 0 < r) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (h : Roots μ Z Zs R G)
    (hVh : IsRightSVD (sampleT Ys Zs R * G) Vh) (hρ0 : 0 ≤ ρ)
    (hρ : ‖sampleT Ys Zs R - whitenedOLS μ Y Z R‖ ≤ ρ * ‖whitenedOLS μ Y Z R‖)
    (hε : ‖R * (moment (empirical n) Zs Zs)⁻¹ * R - 1‖ ≤ ε)
    (hgap : ρ + 4 * ε < relGap r (whitenedOLS μ Y Z R)) :
    risk K μ Y Z (erm Ys Zs R G Vh r) ≤ oracleRisk K μ Y Z R r
      + oracleGuarantee r K (ρ + 4 * ε) (whitenedOLS μ Y Z R) := by
  rw [← h.half_sq] at hε
  set T := whitenedOLS μ Y Z R with hT
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := whitened_oracle hr h.half_symm h.half_nonneg hρ0 hρ hε hgap hVh
  rw [norm_eq_sing_zero, sing_sq] at h1
  have h2 := div_le_div_of_nonneg_right h1 hK
  rw [← excess_eq K hY hZ h] at h2
  have h3 : oracleGuarantee r K (ρ + 4 * ε) T
      = 3 * r * lam T 0 * ((ρ + 4 * ε) / (relGap r T - (ρ + 4 * ε))) ^ 2 / K := by
    rw [oracleGuarantee]; ring
  rw [h3]
  linarith

end Risk

/-! ### The roots exist -/

section RootsExist

open scoped MatrixOrder

/-- Every positive semidefinite matrix has a symmetric positive semidefinite root. -/
lemma exists_root {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∃ G : Matrix (Fin p) (Fin p) ℝ, Gᵀ = G ∧ (∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) ∧ G * G = S := by
  have h0 : (0 : Matrix (Fin p) (Fin p) ℝ) ≤ S := Matrix.nonneg_iff_posSemidef.2 hS
  have h1 : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
  refine ⟨CFC.sqrt S, ?_, fun x => ?_, CFC.sqrt_mul_sqrt_self S h0⟩
  · have := h1.1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · simpa using h1.dotProduct_mulVec_nonneg x

/-- `Roots` holds whenever the population and sample second moments are positive definite. -/
theorem exists_roots {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Fin p → ℝ} {Zs : Fin n → Fin p → ℝ} (h : (moment μ Z Z).PosDef)
    (hs : (moment (empirical n) Zs Zs).PosDef) : ∃ R G, Roots μ Z Zs R G := by
  obtain ⟨R, h1, -, h3⟩ := exists_root h.posSemidef
  have hd : IsUnit R.det := by
    have h4 : IsUnit (R * R).det := by rw [h3]; exact h.det_pos.ne'.isUnit
    rw [Matrix.det_mul] at h4
    exact isUnit_of_mul_isUnit_left h4
  have hF : (R * (moment (empirical n) Zs Zs)⁻¹ * R).PosSemidef := by
    have := hs.inv.posSemidef.mul_mul_conjTranspose_same R
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, h1] at this
  obtain ⟨G, g1, g2, g3⟩ := exists_root hF
  exact ⟨R, G, h1, hd, h3, hs.det_pos.ne'.isUnit, g1, g2, g3⟩

end RootsExist

end JepaIsotropy

import JepaIsotropy.WeightedMoments

/-!
# The term of degree four (Lemma C.1, Part 2)

`E ‖Q_M(G) R‖_F² = Φ`, and the product of the linear and the cubic term has mean zero because the
two terms with two factors `D` cancel the two terms without.
-/

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p d : ℕ} {M : Matrix (Fin m) (Fin p) ℝ} {K : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}
  (W : Matrix (Fin p) (Fin p) ℝ)

/-- Continuity and homogeneity of a trace polynomial. -/
macro "poly4" : tactic => `(tactic| (
  constructor
  · intro α _ a b c e ha hb hc he
    simp only [tw, qw, jw]
    fun_prop
  · intro t A B C D
    simp only [tw, qw, jw, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring))

/-- Trace polynomials as sums of words. -/
macro "words" : tactic => `(tactic| (
  simp only [tw, qw, jw, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_neg]
  ring))

/-! ### Averages of single words -/

section words

variable (h : PInv d M K Pu Pv κ)
include h

lemma PInv.kkt_pv : (K * Kᵀ * Pv).trace = (K * Kᵀ).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.dl]

lemma PInv.ktk_pu (X : Matrix (Fin p) (Fin p) ℝ) :
    (Kᵀ * X * K * Pu).trace = (X * (K * Kᵀ)).trace := by
  rw [Matrix.mul_assoc _ K, h.dr, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- `E ‖M†ᵀ Cᵀ D R‖²`. -/
lemma PInv.word_a :
    ∫ x, onBlk Pu Pv (fun _ _ C D => tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D)) x
        ∂(stdGaussian (Vec m p))
      = (1 - Pu).trace * (W * (1 - Pv)).trace * (K * Kᵀ).trace := by
  have hh : w_Homog 4 (onBlk Pu Pv
    (fun _ _ C D => tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D))) := Poly4.homog (by poly4)
  refine (integral_blocks h.pu.compl h.pv (.inr h.pv.mul_compl)
    (f := fun C D => tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D)) hh).trans ?_
  have e : ∀ C D : Matrix (Fin m) (Fin p) ℝ, tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D)
      = ((C * K * Kᵀ * Cᵀ) * D * W * Dᵀ).trace := by
    intro C D
    have := Matrix.trace_mul_comm (Kᵀ * Cᵀ * D * W * Dᵀ) (C * K)
    simpa only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this
  have e2 : ∀ C : Matrix (Fin m) (Fin p) ℝ, (C * K * Kᵀ * Cᵀ * (1 - Pu)).trace
      = ((1 - Pu) * C * (K * Kᵀ) * Cᵀ).trace := by
    intro C
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [e, integral_trace_block h.pu.compl h.pv.compl, e2, integral_mul_const]
  rw [integral_trace_block h.pu.compl h.pv, h.pu.compl.idem, h.kkt_pv]
  ring

/-- `E ‖D Bᵀ M†ᵀ R‖²`. -/
lemma PInv.word_b :
    ∫ x, onBlk Pu Pv (fun _ B _ D => tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ)) x
        ∂(stdGaussian (Vec m p))
      = (1 - Pu).trace * (1 - Pv).trace * (W * (K * Kᵀ)).trace := by
  have hh : w_Homog 4 (onBlk Pu Pv
    (fun _ B _ D => tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ))) := Poly4.homog (by poly4)
  refine (integral_blocks h.pu h.pv.compl (.inl h.pu.compl_mul)
    (f := fun B D => tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ)) hh).trans ?_
  have e : ∀ B D : Matrix (Fin m) (Fin p) ℝ, tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ)
      = ((1 : Matrix (Fin m) (Fin m) ℝ) * D * (Bᵀ * (Kᵀ * W * K) * B) * Dᵀ).trace := by
    intro B D
    simp only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.one_mul]
  have e2 : ∀ B : Matrix (Fin m) (Fin p) ℝ, (Bᵀ * (Kᵀ * W * K) * B * (1 - Pv)).trace
      = ((1 - Pv) * Bᵀ * (Kᵀ * W * K) * B).trace := by
    intro B
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [e, integral_trace_block h.pu.compl h.pv.compl, e2, integral_const_mul]
  rw [integral_trace_block' h.pu h.pv.compl, h.pv.compl.idem, h.ktk_pu, Matrix.one_mul]
  ring

/-- `E ‖C M† B R‖²`. -/
lemma PInv.word_c :
    ∫ x, onBlk Pu Pv (fun _ B C _ => tw W (C * K * B) (C * K * B)) x ∂(stdGaussian (Vec m p))
      = (1 - Pu).trace * (W * (1 - Pv)).trace * (K * Kᵀ).trace := by
  have hh : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W (C * K * B) (C * K * B))) := Poly4.homog (by poly4)
  refine (integral_blocks h.pu h.pv.compl (.inl h.pu.compl_mul)
    (f := fun B C => tw W (C * K * B) (C * K * B)) hh).trans ?_
  have e : ∀ B C : Matrix (Fin m) (Fin p) ℝ, tw W (C * K * B) (C * K * B)
      = ((1 : Matrix (Fin m) (Fin m) ℝ) * C * (K * B * W * Bᵀ * Kᵀ) * Cᵀ).trace := by
    intro B C
    simp only [tw, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.one_mul]
  have e2 : ∀ B : Matrix (Fin m) (Fin p) ℝ, (K * B * W * Bᵀ * Kᵀ * Pv).trace
      = ((Kᵀ * K) * B * W * Bᵀ).trace := by
    intro B
    have h1 : Kᵀ * Pv = Kᵀ := by
      have := congrArg Matrix.transpose h.dl
      rwa [Matrix.transpose_mul, h.pv.symm] at this
    rw [Matrix.mul_assoc, h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [e, integral_trace_block h.pu.compl h.pv, e2, integral_const_mul]
  have h2 := h.ktk_pu 1
  rw [Matrix.mul_one, Matrix.one_mul] at h2
  rw [integral_trace_block h.pu h.pv.compl, h2, Matrix.one_mul]
  ring

/-- `E tr(P_M W Q_Mᵀ)`-type words with two factors `D` equal those without: the pair with `B`. -/
lemma PInv.cancel_b :
    ∫ x, onBlk Pu Pv (fun _ B _ D => tw W B (Kᵀ * K * B * Dᵀ * D)) x ∂(stdGaussian (Vec m p))
      = ∫ x, onBlk Pu Pv (fun _ B C _ => tw W B (Kᵀ * Cᵀ * C * K * B)) x
          ∂(stdGaussian (Vec m p)) := by
  have h1 : w_Homog 4 (onBlk Pu Pv
    (fun _ B _ D => tw W B (Kᵀ * K * B * Dᵀ * D))) := Poly4.homog (by poly4)
  have h2 : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W B (Kᵀ * Cᵀ * C * K * B))) := Poly4.homog (by poly4)
  refine (integral_blocks h.pu h.pv.compl (.inl h.pu.compl_mul)
    (f := fun B D => tw W B (Kᵀ * K * B * Dᵀ * D)) h1).trans (Eq.trans ?_
    (integral_blocks h.pu h.pv.compl (.inl h.pu.compl_mul)
      (f := fun B C => tw W B (Kᵀ * Cᵀ * C * K * B)) h2).symm)
  have e1 : ∀ B D : Matrix (Fin m) (Fin p) ℝ, tw W B (Kᵀ * K * B * Dᵀ * D)
      = ((Bᵀ * Kᵀ * K * B * W) * Dᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * D).trace := by
    intro B D
    have := Matrix.trace_mul_comm (B * W * Dᵀ * D) (Bᵀ * Kᵀ * K)
    simpa only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.one_mul] using this
  have e2 : ∀ B C : Matrix (Fin m) (Fin p) ℝ, tw W B (Kᵀ * Cᵀ * C * K * B)
      = ((K * B * W * Bᵀ * Kᵀ) * Cᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * C).trace := by
    intro B C
    have := Matrix.trace_mul_comm (B * W * Bᵀ * Kᵀ * Cᵀ * C) K
    simpa only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.one_mul] using this
  have e3 : ∀ X : Matrix (Fin m) (Fin p) ℝ,
      ((Pu * X * (1 - Pv))ᵀ * Kᵀ * K * (Pu * X * (1 - Pv)) * W * (1 - Pv)).trace
        = (K * (Pu * X * (1 - Pv)) * W * (Pu * X * (1 - Pv))ᵀ * Kᵀ * Pv).trace := by
    intro X
    have hb : (1 - Pv) * (Pu * X * (1 - Pv))ᵀ = (Pu * X * (1 - Pv))ᵀ := by
      have := congrArg Matrix.transpose (h.blk X).bq
      rwa [Matrix.transpose_mul, h.pv.compl.symm] at this
    generalize Pu * X * (1 - Pv) = B at *
    have t1 := Matrix.trace_mul_comm (Bᵀ * Kᵀ * K * B * W) (1 - Pv)
    have t2 := Matrix.trace_mul_comm (Bᵀ * Kᵀ) (K * B * W)
    have t3 := Matrix.trace_mul_comm (K * B * W * Bᵀ * Kᵀ) Pv
    simp only [Matrix.mul_assoc, assoc_eq hb, assoc_eq h.dl] at t1 t2 t3 ⊢
    rw [t1, t2, t3]
  simp only [e1, e2, integral_trace_block' h.pu.compl h.pv.compl,
    integral_trace_block' h.pu.compl h.pv, e3]

/-- The pair with `C`. -/
lemma PInv.cancel_c :
    ∫ x, onBlk Pu Pv (fun _ _ C D => tw W C (D * Dᵀ * C * K * Kᵀ)) x ∂(stdGaussian (Vec m p))
      = ∫ x, onBlk Pu Pv (fun _ B C _ => tw W C (C * K * B * Bᵀ * Kᵀ)) x
          ∂(stdGaussian (Vec m p)) := by
  have h1 : w_Homog 4 (onBlk Pu Pv
    (fun _ _ C D => tw W C (D * Dᵀ * C * K * Kᵀ))) := Poly4.homog (by poly4)
  have h2 : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W C (C * K * B * Bᵀ * Kᵀ))) := Poly4.homog (by poly4)
  refine (integral_blocks h.pu.compl h.pv (.inr h.pv.mul_compl)
    (f := fun C D => tw W C (D * Dᵀ * C * K * Kᵀ)) h1).trans (Eq.trans ?_
    (integral_blocks h.pu.compl h.pv (.inr h.pv.mul_compl)
      (f := fun C B => tw W C (C * K * B * Bᵀ * Kᵀ)) h2).symm)
  have e1 : ∀ C D : Matrix (Fin m) (Fin p) ℝ, tw W C (D * Dᵀ * C * K * Kᵀ)
      = ((C * W * K * Kᵀ * Cᵀ) * D * (1 : Matrix (Fin p) (Fin p) ℝ) * Dᵀ).trace := by
    intro C D
    simp only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.one_mul]
  have e2 : ∀ C B : Matrix (Fin m) (Fin p) ℝ, tw W C (C * K * B * Bᵀ * Kᵀ)
      = ((Kᵀ * Cᵀ * C * W * K) * B * (1 : Matrix (Fin p) (Fin p) ℝ) * Bᵀ).trace := by
    intro C B
    have := Matrix.trace_mul_comm (C * W * K * B * Bᵀ) (Kᵀ * Cᵀ)
    simpa only [tw, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.one_mul] using this
  have e3 : ∀ X : Matrix (Fin m) (Fin p) ℝ,
      (((1 - Pu) * X * Pv) * W * K * Kᵀ * ((1 - Pu) * X * Pv)ᵀ * (1 - Pu)).trace
        = (Kᵀ * ((1 - Pu) * X * Pv)ᵀ * ((1 - Pu) * X * Pv) * W * K * Pu).trace := by
    intro X
    have hb := (h.blk X).pc
    generalize (1 - Pu) * X * Pv = C at *
    have t1 := Matrix.trace_mul_comm (C * W * K * Kᵀ * Cᵀ) (1 - Pu)
    have t2 := Matrix.trace_mul_comm (C * W * K) (Kᵀ * Cᵀ)
    simp only [Matrix.mul_assoc, assoc_eq hb, h.dr] at t1 t2 ⊢
    rw [t1, t2]
  simp only [e1, e2, integral_trace_block h.pu.compl h.pv.compl,
    integral_trace_block h.pu h.pv.compl, e3]

/-! ### The two averages of degree four -/

/-- `E ‖Q_M(G) R‖_F² = Φ`. -/
theorem PInv.integral_quad (hM : M.rank = d) :
    ∫ x : Vec m p, (quad K Pu Pv (toM x) * W * (quad K Pu Pv (toM x))ᵀ).trace ∂(stdGaussian _)
      = (m - d) * ((p - d) * (W * (K * Kᵀ)).trace
          + 2 * (W * (1 - Pv)).trace * (K * Kᵀ).trace) := by
  have s1 := flip_d (Pu := Pu) (Pv := Pv) (f := fun _ B C D => tw W (qw K B C D) (qw K B C D))
    (g := fun _ B C D => tw W (Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ) (Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ)
      + tw W (C * K * B) (C * K * B)) h.pu h.pv (by poly4) (fun A B C D => by words)
  have s2 := flip_c (Pu := Pu) (Pv := Pv)
    (f := fun _ B C D => tw W (Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ) (Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ)
      + tw W (C * K * B) (C * K * B))
    (g := fun _ B C D => tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D) + tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ)
      + tw W (C * K * B) (C * K * B)) h.pu h.pv (by poly4) (fun A B C D => by words)
  have i1 : w_Homog 4 (onBlk Pu Pv
    (fun _ _ C D => tw W (Kᵀ * Cᵀ * D) (Kᵀ * Cᵀ * D))) := Poly4.homog (by poly4)
  have i2 : w_Homog 4 (onBlk Pu Pv
    (fun _ B _ D => tw W (D * Bᵀ * Kᵀ) (D * Bᵀ * Kᵀ))) := Poly4.homog (by poly4)
  have i3 : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W (C * K * B) (C * K * B))) := Poly4.homog (by poly4)
  have s3 := integral_add (i1.integrable.add i2.integrable) i3.integrable
  have s4 := integral_add i1.integrable i2.integrable
  have e : ∀ x : Vec m p, (quad K Pu Pv (toM x) * W * (quad K Pu Pv (toM x))ᵀ).trace
      = onBlk Pu Pv (fun _ B C D => tw W (qw K B C D) (qw K B C D)) x := by
    intro x; rw [h.quad_blk]; rfl
  simp only [e]
  refine (s1.trans (s2.trans (s3.trans (congrArg (· + _) s4)))).trans ?_
  rw [h.word_a, h.word_b, h.word_c, trace_compl, trace_compl, h.trace_pu hM, h.trace_pv hM]
  ring

/-- The linear and the cubic term are orthogonal on average. -/
theorem PInv.integral_cross :
    ∫ x : Vec m p, (tang Pu Pv (toM x) * W * (cubic K Pu Pv (toM x))ᵀ).trace ∂(stdGaussian _)
      = 0 := by
  have s1 := flip_d (Pu := Pu) (Pv := Pv) (f := fun A B C D => tw W (A + B + C) (jw K A B C D))
    (g := fun A B C D => tw W (A + B + C) (Kᵀ * K * B * Dᵀ * D - C * K * A * K * B
      - Kᵀ * Cᵀ * C * K * B + D * Dᵀ * C * K * Kᵀ - C * K * B * Bᵀ * Kᵀ))
    h.pu h.pv (by poly4) (fun A B C D => by words)
  have s2 := flip_a (Pu := Pu) (Pv := Pv)
    (f := fun A B C D => tw W (A + B + C) (Kᵀ * K * B * Dᵀ * D - C * K * A * K * B
      - Kᵀ * Cᵀ * C * K * B + D * Dᵀ * C * K * Kᵀ - C * K * B * Bᵀ * Kᵀ))
    (g := fun A B C D => tw W (B + C) (Kᵀ * K * B * Dᵀ * D
      - Kᵀ * Cᵀ * C * K * B + D * Dᵀ * C * K * Kᵀ - C * K * B * Bᵀ * Kᵀ)
      - tw W A (C * K * A * K * B))
    h.pu h.pv (by poly4) (fun A B C D => by words)
  have s3 := flip_c (Pu := Pu) (Pv := Pv)
    (f := fun A B C D => tw W (B + C) (Kᵀ * K * B * Dᵀ * D
      - Kᵀ * Cᵀ * C * K * B + D * Dᵀ * C * K * Kᵀ - C * K * B * Bᵀ * Kᵀ)
      - tw W A (C * K * A * K * B))
    (g := fun _ B C D => (tw W B (Kᵀ * K * B * Dᵀ * D) - tw W B (Kᵀ * Cᵀ * C * K * B))
      + (tw W C (D * Dᵀ * C * K * Kᵀ) - tw W C (C * K * B * Bᵀ * Kᵀ)))
    h.pu h.pv (by poly4) (fun A B C D => by words)
  have i1 : w_Homog 4 (onBlk Pu Pv
    (fun _ B _ D => tw W B (Kᵀ * K * B * Dᵀ * D))) := Poly4.homog (by poly4)
  have i2 : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W B (Kᵀ * Cᵀ * C * K * B))) := Poly4.homog (by poly4)
  have i3 : w_Homog 4 (onBlk Pu Pv
    (fun _ _ C D => tw W C (D * Dᵀ * C * K * Kᵀ))) := Poly4.homog (by poly4)
  have i4 : w_Homog 4 (onBlk Pu Pv
    (fun _ B C _ => tw W C (C * K * B * Bᵀ * Kᵀ))) := Poly4.homog (by poly4)
  have s4 := integral_add (i1.integrable.sub i2.integrable) (i3.integrable.sub i4.integrable)
  have s5 := integral_sub i1.integrable i2.integrable
  have s6 := integral_sub i3.integrable i4.integrable
  have e : ∀ x : Vec m p, (tang Pu Pv (toM x) * W * (cubic K Pu Pv (toM x))ᵀ).trace
      = onBlk Pu Pv (fun A B C D => tw W (A + B + C) (jw K A B C D)) x := by
    intro x; rw [h.cubic_blk, tang_blk]; rfl
  simp only [e]
  refine (s1.trans (s2.trans (s3.trans (s4.trans (congrArg₂ (· + ·) s5 s6))))).trans ?_
  rw [h.cancel_b, h.cancel_c]
  ring

end words

end JepaIsotropy

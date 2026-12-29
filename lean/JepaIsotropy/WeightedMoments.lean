import JepaIsotropy.WeightedWick

/-!
# The coefficients of the weighted loss (Lemma C.1, Part 2)

In the blocks `A`, `B`, `C`, `D` of `G` the averages of the terms of degree two and four are
`Ψ` and `Φ`.  The product of the linear and the cubic term has mean zero.
-/

set_option linter.unusedSimpArgs false

namespace JepaIsotropy

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m p d : ℕ}

/-! ### The terms in blocks -/

/-- The products that vanish, and the projections, for the blocks of a matrix. -/
structure Blk (K : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (A B C D : Matrix (Fin m) (Fin p) ℝ) : Prop where
  kc : K * C = 0
  kd : K * D = 0
  bk : B * K = 0
  dk : D * K = 0
  pa : P * A = 0
  pb : P * B = 0
  pc : P * C = C
  pd : P * D = D
  aq : A * Q = 0
  bq : B * Q = B
  cq : C * Q = 0
  dq : D * Q = D
  ac : Aᵀ * C = 0
  ad : Aᵀ * D = 0
  da : D * Aᵀ = 0
  ba : B * Aᵀ = 0

lemma assoc_zero {a b c e : ℕ} {X : Matrix (Fin a) (Fin b) ℝ} {Y : Matrix (Fin b) (Fin c) ℝ}
    (h : X * Y = 0) (Z : Matrix (Fin c) (Fin e) ℝ) : X * (Y * Z) = 0 := by
  rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

lemma assoc_eq {a b c e : ℕ} {X : Matrix (Fin a) (Fin b) ℝ} {Y : Matrix (Fin b) (Fin c) ℝ}
    {W : Matrix (Fin a) (Fin c) ℝ} (h : X * Y = W) (Z : Matrix (Fin c) (Fin e) ℝ) :
    X * (Y * Z) = W * Z := by
  rw [← Matrix.mul_assoc, h]

lemma tr_zero {a b c : ℕ} {X : Matrix (Fin a) (Fin b) ℝ} {Y : Matrix (Fin b) (Fin c) ℝ}
    (h : X * Y = 0) : Yᵀ * Xᵀ = 0 := by
  rw [← Matrix.transpose_mul, h, Matrix.transpose_zero]

/-- The quadratic term in blocks. -/
def qw (K : Matrix (Fin p) (Fin m) ℝ) (B C D : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ + C * K * B

/-- The cubic term in blocks. -/
def jw (K : Matrix (Fin p) (Fin m) ℝ) (A B C D : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  C * K * Kᵀ * Cᵀ * D + D * Bᵀ * Kᵀ * K * B - C * K * A * K * B
    + Kᵀ * K * B * Dᵀ * D - Kᵀ * Aᵀ * Kᵀ * Cᵀ * D - Kᵀ * Cᵀ * C * K * B
    + D * Dᵀ * C * K * Kᵀ - D * Bᵀ * Kᵀ * Aᵀ * Kᵀ - C * K * B * Bᵀ * Kᵀ
    - Kᵀ * Cᵀ * D * Bᵀ * Kᵀ

lemma Blk.cub_eq {K : Matrix (Fin p) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {A B C D : Matrix (Fin m) (Fin p) ℝ} (h : Blk K P Q A B C D) :
    cub K P Q (A + B + C) (qw K B C D) D = jw K A B C D := by
  have ck := tr_zero h.kc
  have dk := tr_zero h.kd
  have kb := tr_zero h.bk
  have kd := tr_zero h.dk
  simp only [cub, qw, jw, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    h.kc, h.kd, h.bk, h.dk, h.pa, h.pb, h.pc, h.pd, h.aq, h.bq, h.cq, h.dq, h.ac, h.ad, h.da, h.ba,
    ck, dk, kb, kd, assoc_zero h.kc, assoc_zero h.kd, assoc_zero h.bk, assoc_zero h.dk,
    assoc_zero h.pa, assoc_zero h.pb, assoc_eq h.pc, assoc_eq h.pd, assoc_zero h.aq,
    assoc_eq h.bq, assoc_zero h.cq, assoc_eq h.dq, assoc_zero h.ac, assoc_zero h.ad,
    assoc_zero h.da, assoc_zero h.ba, assoc_zero ck, assoc_zero dk, assoc_zero kb, assoc_zero kd,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  abel

section blocks

variable {M : Matrix (Fin m) (Fin p) ℝ} {K : Matrix (Fin p) (Fin m) ℝ}
  {Pu : Matrix (Fin m) (Fin m) ℝ} {Pv : Matrix (Fin p) (Fin p) ℝ} {κ : ℝ}

lemma IsProj.mul_compl {P : Matrix (Fin p) (Fin p) ℝ} (h : IsProj P) : P * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, h.idem, sub_self]

lemma IsProj.compl_mul {P : Matrix (Fin p) (Fin p) ℝ} (h : IsProj P) : (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.idem, sub_self]

lemma PInv.blk (h : PInv d M K Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    Blk K (1 - Pu) (1 - Pv) (Pu * H * Pv) (Pu * H * (1 - Pv)) ((1 - Pu) * H * Pv)
      ((1 - Pu) * H * (1 - Pv)) := by
  have u1 := h.pu.mul_compl
  have u2 := h.pu.compl_mul
  have v1 := h.pv.mul_compl
  have v2 := h.pv.compl_mul
  have u3 := h.pu.compl.idem
  have v3 := h.pv.compl.idem
  have us := h.pu.symm
  have vs := h.pv.symm
  have us' := h.pu.compl.symm
  have vs' := h.pv.compl.symm
  constructor <;>
    simp only [Matrix.transpose_mul, us, vs, us', vs', Matrix.mul_assoc, u1, u2, v1, v2, u3, v3,
      h.md_perp, h.perp_md, assoc_zero h.md_perp, assoc_zero u1, assoc_zero u2, assoc_zero v1,
      assoc_zero v2, assoc_eq u3, Matrix.mul_zero]

lemma tang_blk (H : Matrix (Fin m) (Fin p) ℝ) :
    tang Pu Pv H = Pu * H * Pv + Pu * H * (1 - Pv) + (1 - Pu) * H * Pv := by
  simp only [tang, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  abel

lemma PInv.quad_blk (h : PInv d M K Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    quad K Pu Pv H = qw K (Pu * H * (1 - Pv)) ((1 - Pu) * H * Pv) ((1 - Pu) * H * (1 - Pv)) := by
  have hb := h.blk H
  rw [h.quad_eq, tang_blk, normal]
  generalize Pu * H * Pv = A at *
  generalize Pu * H * (1 - Pv) = B at *
  generalize (1 - Pu) * H * Pv = C at *
  generalize (1 - Pu) * H * (1 - Pv) = D at *
  have ck := tr_zero hb.kc
  have kb := tr_zero hb.bk
  simp only [qw, Matrix.transpose_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hb.kc, hb.ad, hb.da,
    hb.aq, hb.bq, hb.cq, ck, kb, assoc_zero hb.kc, assoc_zero hb.bk, assoc_zero hb.pa,
    assoc_zero hb.pb, assoc_eq hb.pc, assoc_zero hb.ad, assoc_zero hb.da, assoc_zero kb,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma PInv.cubic_blk (h : PInv d M K Pu Pv κ) (H : Matrix (Fin m) (Fin p) ℝ) :
    cubic K Pu Pv H = jw K (Pu * H * Pv) (Pu * H * (1 - Pv)) ((1 - Pu) * H * Pv)
      ((1 - Pu) * H * (1 - Pv)) := by
  rw [cubic, h.quad_blk, tang_blk, normal, (h.blk H).cub_eq]

/-! ### Traces of the projections -/

lemma IsProj.trace_eq_rank {P : Matrix (Fin p) (Fin p) ℝ} (h : IsProj P) : P.trace = P.rank := by
  have h1 : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun x => LinearMap.mem_range_self _ _, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h.idem]
  have h2 := h1.trace
  rw [← Matrix.trace_mulVecLin_eq P, h2, Matrix.finrank_range_mulVecLin]

lemma PInv.trace_pv (h : PInv d M K Pu Pv κ) (hM : M.rank = d) : Pv.trace = d := by
  have h1 : Pv.rank ≤ d := by
    calc Pv.rank = (K * M).rank := by rw [h.hv]
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
      _ = d := hM
  rw [h.pv.trace_eq_rank, le_antisymm h1 h.rk]

lemma PInv.trace_pu (h : PInv d M K Pu Pv κ) (hM : M.rank = d) : Pu.trace = d := by
  rw [← h.hu, Matrix.trace_mul_comm, h.hv, h.trace_pv hM]

lemma trace_compl (P : Matrix (Fin p) (Fin p) ℝ) : (1 - P).trace = p - P.trace := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]

/-! ### Degree two -/

variable (W : Matrix (Fin p) (Fin p) ℝ)

/-- `E tr(P_M(G) W P_M(G)ᵀ) = Ψ`. -/
theorem PInv.integral_tang (h : PInv d M K Pu Pv κ) (hM : M.rank = d) :
    ∫ x : Vec m p, (tang Pu Pv (toM x) * W * (tang Pu Pv (toM x))ᵀ).trace ∂(stdGaussian _)
      = d * W.trace + (m - d) * (W * Pv).trace := by
  have e : ∀ x : Vec m p, (tang Pu Pv (toM x) * W * (tang Pu Pv (toM x))ᵀ).trace
      = (Pu * toM x * W * (toM x)ᵀ).trace
        + ((1 - Pu) * toM x * (Pv * W * Pv) * (toM x)ᵀ).trace := by
    intro x
    have e1 : tang Pu Pv (toM x) = Pu * toM x + (1 - Pu) * toM x * Pv := by
      simp only [tang, Matrix.sub_mul, Matrix.one_mul]; abel
    have z1 := h.pu.mul_compl
    have z2 := h.pu.compl_mul
    rw [e1]
    generalize toM x = X
    simp only [Matrix.transpose_add, Matrix.transpose_mul, h.pu.symm, h.pu.compl.symm, h.pv.symm,
      Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have t1 : (Pu * X * W * (Xᵀ * Pu)).trace = (Pu * X * W * Xᵀ).trace := by
      have := Matrix.trace_mul_comm (Pu * X * W * Xᵀ) Pu
      simpa only [Matrix.mul_assoc, assoc_eq h.pu.idem] using this
    have t2 : (Pu * X * W * (Pv * (Xᵀ * (1 - Pu)))).trace = 0 := by
      have := Matrix.trace_mul_comm (Pu * X * W * (Pv * Xᵀ)) (1 - Pu)
      simpa only [Matrix.mul_assoc, assoc_zero z2, Matrix.trace_zero] using this
    have t3 : ((1 - Pu) * X * Pv * W * (Xᵀ * Pu)).trace = 0 := by
      have := Matrix.trace_mul_comm ((1 - Pu) * X * Pv * W * Xᵀ) Pu
      simpa only [Matrix.mul_assoc, assoc_zero z1, Matrix.trace_zero] using this
    have t4 : ((1 - Pu) * X * Pv * W * (Pv * (Xᵀ * (1 - Pu)))).trace
        = ((1 - Pu) * X * (Pv * W * Pv) * Xᵀ).trace := by
      have := Matrix.trace_mul_comm ((1 - Pu) * X * Pv * W * (Pv * Xᵀ)) (1 - Pu)
      simpa only [Matrix.mul_assoc, assoc_eq h.pu.compl.idem] using this
    rw [t1, t2, t3, t4]
    ring
  have hi : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin p) (Fin p) ℝ),
      Integrable (fun x : Vec m p => (X * toM x * Y * (toM x)ᵀ).trace) (stdGaussian _) := by
    intro X Y
    refine w_Homog.integrable (k := 2) ⟨?_, fun c x => ?_⟩
    · have := continuous_toM (m := m) (p := p)
      fun_prop
    · simp only [toM_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
      ring
  simp only [e]
  rw [integral_add (hi _ _) (hi _ _), integral_trace, integral_trace, trace_compl,
    h.trace_pu hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.pv.idem, Matrix.trace_mul_comm Pv]

/-! ### The square of the quadratic term -/

section quadratic

/-- `tr(X W Yᵀ)`. -/
def tw (X Y : Matrix (Fin m) (Fin p) ℝ) : ℝ := (X * W * Yᵀ).trace

variable (Pu Pv) in
/-- A function of the four blocks. -/
def onBlk (f : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ →
    Matrix (Fin m) (Fin p) ℝ → ℝ) (x : Vec m p) : ℝ :=
  f (Pu * toM x * Pv) (Pu * toM x * (1 - Pv)) ((1 - Pu) * toM x * Pv)
    ((1 - Pu) * toM x * (1 - Pv))

/-- A polynomial in the blocks. -/
structure Poly4 (f : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ →
    Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ → ℝ) : Prop where
  cont : ∀ {α : Type} [TopologicalSpace α] {a b c e : α → Matrix (Fin m) (Fin p) ℝ},
    Continuous a → Continuous b → Continuous c → Continuous e →
      Continuous fun x => f (a x) (b x) (c x) (e x)
  hom : ∀ (t : ℝ) A B C D, f (t • A) (t • B) (t • C) (t • D) = t ^ 4 * f A B C D

lemma Poly4.homog {f : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ →
    Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ → ℝ} (h : Poly4 f) :
    w_Homog 4 (onBlk Pu Pv f) := by
  have hc : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin p) (Fin p) ℝ),
      Continuous fun x : Vec m p => X * toM x * Y := by
    intro X Y
    have := continuous_toM (m := m) (p := p)
    fun_prop
  refine ⟨h.cont (hc _ _) (hc _ _) (hc _ _) (hc _ _), fun c x => ?_⟩
  simp only [onBlk, toM_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact h.hom c _ _ _ _

variable {f g : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ →
    Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ → ℝ}

lemma sgn_same {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} (hP : IsProj P)
    (hQ : IsProj Q) (x : Vec m p) : P * toM (sgn P Q x) * Q = -(P * toM x * Q) := by
  rw [toM_sgn]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    hQ.idem, assoc_eq hP.idem]
  module

lemma sgn_other {P P' : Matrix (Fin m) (Fin m) ℝ} {Q Q' : Matrix (Fin p) (Fin p) ℝ}
    (h : P' * P = 0 ∨ Q * Q' = 0) (x : Vec m p) :
    P' * toM (sgn P Q x) * Q' = P' * toM x * Q' := by
  rw [toM_sgn]
  rcases h with h | h
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      assoc_zero h, smul_zero, sub_zero]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      h, Matrix.mul_zero, smul_zero, sub_zero]

/-- Only the part even in `D` contributes. -/
lemma flip_d (hu : IsProj Pu) (hv : IsProj Pv) (hf : Poly4 f)
    (h : ∀ A B C D, f A B C D + f A B C (-D) = 2 * g A B C D) :
    ∫ x, onBlk Pu Pv f x ∂(stdGaussian _) = ∫ x, onBlk Pu Pv g x ∂(stdGaussian _) := by
  refine integral_flip (sgn (1 - Pu) (1 - Pv)) (norm_sgn hu.compl hv.compl) hf.homog fun x => ?_
  simp only [onBlk]
  rw [sgn_same hu.compl hv.compl, sgn_other (.inl hu.mul_compl), sgn_other (.inl hu.mul_compl),
    sgn_other (.inr hv.compl_mul), h]

/-- Only the part even in `C` contributes. -/
lemma flip_c (hu : IsProj Pu) (hv : IsProj Pv) (hf : Poly4 f)
    (h : ∀ A B C D, f A B C D + f A B (-C) D = 2 * g A B C D) :
    ∫ x, onBlk Pu Pv f x ∂(stdGaussian _) = ∫ x, onBlk Pu Pv g x ∂(stdGaussian _) := by
  refine integral_flip (sgn (1 - Pu) Pv) (norm_sgn hu.compl hv) hf.homog fun x => ?_
  simp only [onBlk]
  rw [sgn_same hu.compl hv, sgn_other (.inl hu.mul_compl), sgn_other (.inl hu.mul_compl),
    sgn_other (.inr hv.mul_compl), h]

/-- Only the part even in `A` contributes. -/
lemma flip_a (hu : IsProj Pu) (hv : IsProj Pv) (hf : Poly4 f)
    (h : ∀ A B C D, f A B C D + f (-A) B C D = 2 * g A B C D) :
    ∫ x, onBlk Pu Pv f x ∂(stdGaussian _) = ∫ x, onBlk Pu Pv g x ∂(stdGaussian _) := by
  refine integral_flip (sgn Pu Pv) (norm_sgn hu hv) hf.homog fun x => ?_
  simp only [onBlk]
  rw [sgn_same hu hv, sgn_other (.inl hu.compl_mul), sgn_other (.inl hu.compl_mul),
    sgn_other (.inr hv.mul_compl), h]

end quadratic

end blocks

end JepaIsotropy

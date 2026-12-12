import OMAStatements.S_mo_125073
import Mathlib

/-! Elementary matrix computations: skew-Hermitian decomposition, trace parts, gl_n = sl_n ⊕ scalars,
unipotent G_a facts, ℚ-linearity of additive maps, and block-matrix identities. -/

namespace OMA.Sol125073
open OMA.S_mo_125073 Matrix

lemma matBr_apply (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) : matBr n X Y = X * Y - Y * X := rfl

lemma part1a (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  refine ⟨((1/2 : ℂ) • (X - Xᴴ), (-Complex.I/2) • (X + Xᴴ)), ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold isSkewHermitian
    ext i j
    simp [conjTranspose_apply]
    ring
  · unfold isSkewHermitian
    ext i j
    simp [conjTranspose_apply]
    ring
  · ext i j
    simp
    ring_nf
    try simp
    try ring
  · rintro ⟨A, B⟩ ⟨hA, hB, hX⟩
    have hA' : ∀ i j, star (A j i) = - A i j := fun i j => by
      have := congrFun (congrFun hA i) j
      simpa [conjTranspose_apply] using this
    have hB' : ∀ i j, star (B j i) = - B i j := fun i j => by
      have := congrFun (congrFun hB i) j
      simpa [conjTranspose_apply] using this
    have hX' : ∀ i j, X i j = A i j + Complex.I * B i j := fun i j => by
      rw [hX]; simp
    simp only [Prod.mk.injEq]
    constructor
    · ext i j
      have h1 := hX' i j
      have h2 := hX' j i
      have h3 : star (X j i) = star (A j i) + star Complex.I * star (B j i) := by
        rw [h2]; simp
      rw [hA', hB', Complex.star_def, Complex.conj_I] at h3
      simp [conjTranspose_apply]
      rw [h3, h1]
      ring
    · ext i j
      have h1 := hX' i j
      have h2 := hX' j i
      have h3 : star (X j i) = star (A j i) + star Complex.I * star (B j i) := by
        rw [h2]; simp
      rw [hA', hB', Complex.star_def, Complex.conj_I] at h3
      simp [conjTranspose_apply]
      rw [h3, h1]
      ring_nf
      try simp
      try ring

lemma re_trace_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : isSkewHermitian A) :
    A.trace.re = 0 := by
  have := congrArg Matrix.trace h
  rw [trace_conjTranspose, trace_neg] at this
  have h2 := congrArg Complex.re this
  simp at h2
  linarith

lemma part1b (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : isSkewHermitian A) (hB : isSkewHermitian B) :
    ((A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0) := by
  have ha := re_trace_skew hA
  have hb := re_trace_skew hB
  rw [trace_add, trace_smul]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    refine ⟨Complex.ext (by simp [ha]) (by simp; linarith),
      Complex.ext (by simp [hb]) (by simp; linarith)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

lemma trace_br (n : ℕ) (u v : Matrix (Fin n) (Fin n) ℂ) : (matBr n u v).trace = 0 := by
  rw [matBr_apply, trace_sub, trace_mul_comm, sub_self]

lemma derived_le (n : ℕ) :
    derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
  unfold derivedIdeal
  rw [Submodule.span_le]
  rintro z ⟨u, v, rfl⟩
  simp [trace_br]

lemma part1c (n : ℕ) (hn : 1 ≤ n) :
    isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rw [eq_top_iff]
    intro X _
    rw [matrix_eq_sum_single X]
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
    have hs : single i j (X i j) = X i j • single i j (1 : ℂ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hs]
    refine Submodule.smul_mem _ _ ?_
    by_cases hij : i = j
    · subst hij
      have key : single i i (1 : ℂ) =
          (1 / (n : ℂ)) • ∑ k, matBr n (single i k 1) (single k i 1) +
            (1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [matBr_apply, single_mul_single_same, mul_one]
        rw [Finset.sum_sub_distrib, sum_single_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_sub, sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          div_mul_cancel₀ _ hn0, one_smul]
      rw [key]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun k _ => ?_))
        exact Submodule.subset_span ⟨_, _, rfl⟩
      · intro x
        simp [matBr_apply]
    · apply Submodule.mem_sup_left
      have : single i j (1 : ℂ) = matBr n (single i i 1) (single i j 1) := by
        simp [matBr_apply, Ne.symm hij]
      rw [this]
      exact Submodule.subset_span ⟨_, _, rfl⟩
  · rw [eq_bot_iff]
    rintro z ⟨hd, hc⟩
    have ht : z.trace = 0 := by
      have := derived_le n hd
      simpa using this
    have hsc : z ∈ Set.range (Matrix.scalar (Fin n)) := by
      apply mem_range_scalar_of_commute_single
      intro i j _
      have := hc (single i j 1)
      rw [matBr_apply, sub_eq_zero] at this
      exact this.symm
    obtain ⟨c, rfl⟩ := hsc
    simp at ht
    rcases ht with h | h
    · exact absurd h (by exact_mod_cast (show n ≠ 0 by omega))
    · simp [h]

lemma unip_pow (z : ℂ) (m : ℕ) : unipMat z ^ m = unipMat (m * z) := by
  induction m with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma part2 :
    ((∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) ∧
        matBr 2 (unipLie z₁) (unipLie z₂) = 0) ∧
     (∀ z : ℂ, (isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) → z = 0) ∧
     (∀ (φ : ℂ → ℂ), (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂) →
        ∀ (w : ℂ) (m : ℕ), 0 < m → w ^ m = 1 → φ w = 0)) := by
  refine ⟨fun z₁ z₂ => ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [matBr_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipLie, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro z (h | ⟨m, hm, h⟩)
    · have := congrFun (congrFun h 0) 1
      simpa [unipMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] using this
    · rw [unip_pow] at h
      have := congrFun (congrFun h 0) 1
      simp [unipMat] at this
      rcases this with h1 | h1
      · omega
      · exact h1
  · intro φ hφ w m hm hw
    have hw0 : w ≠ 0 := by
      rintro rfl; simp [zero_pow (by omega : m ≠ 0)] at hw
    have h1 : φ 1 = 0 := by
      have := hφ 1 1 one_ne_zero one_ne_zero
      simpa using this
    have hp : ∀ k : ℕ, φ (w ^ k) = k * φ w := by
      intro k
      induction k with
      | zero => simp [h1]
      | succ k ih =>
        rw [pow_succ, hφ _ _ (pow_ne_zero _ hw0) hw0, ih]
        push_cast; ring
    have := hp m
    rw [hw, h1] at this
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    exact (mul_eq_zero.mp this.symm).resolve_left hm'

lemma part3 :
    (∀ (ψ : ℂ → ℂ), (∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂) →
      ψ 1 = 0 → ψ Complex.I = 0 →
      ∀ (a b : ℚ), ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0) := by
  intro ψ hadd h1 hI a b
  let f : ℂ →+ ℂ := AddMonoidHom.mk' ψ hadd
  have ha : ψ (a : ℂ) = 0 := by
    have := map_ratCast_smul f ℂ ℂ a 1
    simp only [smul_eq_mul, mul_one] at this
    change ψ _ = _ at this
    rw [this]
    change (a : ℂ) * ψ 1 = 0
    rw [h1, mul_zero]
  have hb : ψ ((b : ℂ) * Complex.I) = 0 := by
    have := map_ratCast_smul f ℂ ℂ b Complex.I
    simp only [smul_eq_mul] at this
    change ψ _ = _ at this
    rw [this]
    change (b : ℂ) * ψ Complex.I = 0
    rw [hI, mul_zero]
  rw [hadd, ha, hb, add_zero]

lemma blockExt_mul (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) := by
  ext r c
  rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
    simp [blockExt, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring

lemma part4 :
    (∀ (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) ∧
      blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 ∧
      blockExt k m v₁ 1 * blockExt k m v₂ A₂ = blockExt k m v₂ A₂ * blockExt k m v₁ 1 ∧
      (blockExt k m v₁ 1 - 1) ^ 2 = 0 ∧
      (blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂)) := by
  intro k m v₁ v₂ A₁ A₂
  refine ⟨blockExt_mul _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · ext r c
    rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
      simp [blockExt, Matrix.one_apply]
  · rw [blockExt_mul, blockExt_mul, add_comm, Matrix.one_mul, Matrix.mul_one]
  · rw [pow_two]
    ext r c
    rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
      simp [blockExt, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · constructor
    · intro h
      refine ⟨funext fun i => ?_, Matrix.ext fun i j => ?_⟩
      · have := congrFun (congrFun h (Sum.inl i)) (Sum.inr (Sum.inl ()))
        simpa [blockExt] using this
      · have := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
        simpa [blockExt] using this
    · rintro ⟨rfl, rfl⟩; rfl

end OMA.Sol125073

theorem OMA.solution : type_of% @OMA.S_mo_125073.main := by
  refine ⟨fun n X => OMA.Sol125073.part1a n X, fun n A B hA hB => OMA.Sol125073.part1b n A B hA hB,
    fun n hn => OMA.Sol125073.part1c n hn, OMA.Sol125073.part2, OMA.Sol125073.part3,
    OMA.Sol125073.part4⟩

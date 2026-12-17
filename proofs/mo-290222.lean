import OMAStatements.S_mo_290222
import Mathlib

namespace OMA.P_mo_290222
open OMA.S_mo_290222 Matrix

variable {L M N : ℕ}

abbrev SM (M N : ℕ) := Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ

lemma str_mul (A B : SM M N) : superTrace (A * B) =
    trace (A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁) -
      trace (A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂) := by
  simp only [superTrace, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
    Matrix.toBlocks₂₂, Matrix.of_apply, Finset.sum_add_distrib]

lemma str_sub (A B : SM M N) : superTrace (A - B) = superTrace A - superTrace B := by
  simp only [superTrace, Matrix.sub_apply, Finset.sum_sub_distrib]; ring

lemma str_smul (c : ℚ) (A : SM M N) : superTrace (c • A) = c * superTrace A := by
  simp only [superTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma homog_even {A : SM M N} (h : isHomog false A) : A.toBlocks₁₂ = 0 ∧ A.toBlocks₂₁ = 0 := by
  simp only [isHomog, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨by ext i j; exact h.1 i j, by ext i j; exact h.2 i j⟩

lemma homog_odd {A : SM M N} (h : isHomog true A) : A.toBlocks₁₁ = 0 ∧ A.toBlocks₂₂ = 0 := by
  simp only [isHomog, ↓reduceIte] at h
  exact ⟨by ext i j; exact h.1 i j, by ext i j; exact h.2 i j⟩

lemma str_comm {p q : Bool} {A B : SM M N} (hA : isHomog p A) (hB : isHomog q B) :
    superTrace (A * B) = (if p && q then (-1 : ℚ) else 1) * superTrace (B * A) := by
  rw [str_mul, str_mul]
  cases p <;> cases q
  · obtain ⟨a1, a2⟩ := homog_even hA
    obtain ⟨b1, b2⟩ := homog_even hB
    simp only [a1, a2, b1, b2, Matrix.mul_zero, add_zero, zero_add]
    rw [trace_mul_comm A.toBlocks₁₁, trace_mul_comm A.toBlocks₂₂]
    simp
  · obtain ⟨a1, a2⟩ := homog_even hA
    obtain ⟨b1, b2⟩ := homog_odd hB
    simp [a1, a2, b1, b2]
  · obtain ⟨a1, a2⟩ := homog_odd hA
    obtain ⟨b1, b2⟩ := homog_even hB
    simp [a1, a2, b1, b2]
  · obtain ⟨a1, a2⟩ := homog_odd hA
    obtain ⟨b1, b2⟩ := homog_odd hB
    simp only [a1, a2, b1, b2, Matrix.mul_zero, add_zero, zero_add]
    rw [trace_mul_comm A.toBlocks₁₂, trace_mul_comm A.toBlocks₂₁]
    simp

lemma homog_mul {p q : Bool} {A B : SM M N} (hA : isHomog p A) (hB : isHomog q B) :
    isHomog (xor p q) (A * B) := by
  cases p <;> cases q <;>
    simp only [isHomog, Bool.false_eq_true, Bool.xor_self, Bool.xor_false,
      Bool.xor_true, Bool.not_false, ↓reduceIte] at hA hB ⊢ <;>
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hA.1, hA.2, hB.1, hB.2]

/-! embedding lemmas -/

lemma emb_ll (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin M) :
    (embedGL A : SM M N) (Sum.inl i) (Sum.inl j) =
      if hi : i.1 < L then (if hj : j.1 < L then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) else 0 := rfl

lemma emb_lr (A : Matrix (Fin L) (Fin L) ℚ) (i : Fin M) (j : Fin N) :
    (embedGL A : SM M N) (Sum.inl i) (Sum.inr j) = 0 := rfl

lemma emb_r (A : Matrix (Fin L) (Fin L) ℚ) (i : Fin N) (c : Fin M ⊕ Fin N) :
    (embedGL A : SM M N) (Sum.inr i) c = 0 := by cases c <;> rfl

lemma sum_castLE (hLM : L ≤ M) (g : Fin M → ℚ) (hg : ∀ k : Fin M, L ≤ k.1 → g k = 0) :
    ∑ k : Fin M, g k = ∑ k : Fin L, g (Fin.castLE hLM k) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hLM) (Fin.castLE_injective hLM) _ _ ?_ (fun _ => rfl)
  intro b hb
  apply hg
  by_contra h
  exact hb ⟨⟨b.1, by omega⟩, rfl⟩

lemma emb_mul_left (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ) (X : SM M N) (i : Fin M)
    (c : Fin M ⊕ Fin N) :
    ((embedGL A : SM M N) * X) (Sum.inl i) c =
      if hi : i.1 < L then ∑ k : Fin L, A ⟨i.1, hi⟩ k * X (Sum.inl (Fin.castLE hLM k)) c
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [emb_lr, zero_mul, Finset.sum_const_zero, add_zero, emb_ll]
  by_cases hi : i.1 < L
  · rw [dif_pos hi, sum_castLE hLM]
    · apply Finset.sum_congr rfl
      intro k _
      simp [hi]
    · intro k hk
      simp [show ¬ k.1 < L by omega]
  · simp [hi]

lemma emb_mul_right (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ) (X : SM M N)
    (r : Fin M ⊕ Fin N) (j : Fin M) :
    (X * (embedGL A : SM M N)) r (Sum.inl j) =
      if hj : j.1 < L then ∑ k : Fin L, X r (Sum.inl (Fin.castLE hLM k)) * A k ⟨j.1, hj⟩
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [emb_r, mul_zero, Finset.sum_const_zero, add_zero, emb_ll]
  by_cases hj : j.1 < L
  · rw [dif_pos hj, sum_castLE hLM]
    · apply Finset.sum_congr rfl
      intro k _
      simp [hj]
    · intro k hk
      simp [show ¬ k.1 < L by omega]
  · simp [hj]

lemma emb_mul_inr (A : Matrix (Fin L) (Fin L) ℚ) (X : SM M N) (i : Fin N) (c) :
    ((embedGL A : SM M N) * X) (Sum.inr i) c = 0 := by
  simp [Matrix.mul_apply, emb_r]

lemma mul_emb_inr (A : Matrix (Fin L) (Fin L) ℚ) (X : SM M N) (r) (j : Fin N) :
    (X * (embedGL A : SM M N)) r (Sum.inr j) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [emb_lr, emb_r]

lemma emb_mul (hLM : L ≤ M) (A B : Matrix (Fin L) (Fin L) ℚ) :
    (embedGL (A * B) : SM M N) = (embedGL A : SM M N) * embedGL B := by
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · rw [emb_mul_left hLM, emb_ll]
    by_cases hi : i.1 < L
    · rw [dif_pos hi, dif_pos hi]
      by_cases hj : j.1 < L
      · rw [dif_pos hj, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp [emb_ll, hj]
      · rw [dif_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro k _
        simp [emb_ll, hj]
    · rw [dif_neg hi, dif_neg hi]
  · rw [emb_mul_left hLM, emb_lr]
    split_ifs
    · symm; apply Finset.sum_eq_zero; intro k _; simp [emb_lr]
    · rfl
  · rw [emb_mul_inr, emb_r]
  · rw [emb_mul_inr, emb_r]

lemma single_left (hLM : L ≤ M) (X : SM M N) (a b p : Fin L) (c : Fin M ⊕ Fin N) :
    ((embedGL (Matrix.single a b (1 : ℚ)) : SM M N) * X) (Sum.inl (Fin.castLE hLM p)) c =
      if p = a then X (Sum.inl (Fin.castLE hLM b)) c else 0 := by
  rw [emb_mul_left hLM, dif_pos (by simp)]
  simp only [Matrix.single_apply]
  by_cases hp : p = a
  · subst hp
    simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    · simp
    · rintro ⟨h1, _⟩
      exact hp (by rw [h1]; ext; simp)

lemma single_right (hLM : L ≤ M) (X : SM M N) (a b q : Fin L) (r : Fin M ⊕ Fin N) :
    (X * (embedGL (Matrix.single a b (1 : ℚ)) : SM M N)) r (Sum.inl (Fin.castLE hLM q)) =
      if q = b then X r (Sum.inl (Fin.castLE hLM a)) else 0 := by
  rw [emb_mul_right hLM, dif_pos (by simp)]
  simp only [Matrix.single_apply]
  by_cases hq : q = b
  · subst hq
    simp
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    · simp
    · rintro ⟨_, h2⟩
      exact hq (by rw [h2]; ext; simp)

lemma commutant (hLM : L ≤ M) (X : SM M N) :
    (∀ A : Matrix (Fin L) (Fin L) ℚ,
        embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
      ((∃ c : ℚ, ∀ i j : Fin L,
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
       (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
          X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
       (∀ (i : Fin L) (j : Fin N),
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
          X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0)) := by
  constructor
  · intro h
    have key : ∀ (a b : Fin L) (r c : Fin M ⊕ Fin N),
        ((embedGL (Matrix.single a b (1 : ℚ)) : SM M N) * X) r c =
          (X * (embedGL (Matrix.single a b (1 : ℚ)) : SM M N)) r c :=
      fun a b r c => by rw [h]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨if h0 : 0 < L then X (Sum.inl (Fin.castLE hLM ⟨0, h0⟩))
          (Sum.inl (Fin.castLE hLM ⟨0, h0⟩)) else 0, fun i j => ?_⟩
      have h0 : 0 < L := by have := i.2; omega
      rw [dif_pos h0]
      by_cases hij : i = j
      · subst hij
        have := key ⟨0, h0⟩ i (Sum.inl (Fin.castLE hLM ⟨0, h0⟩)) (Sum.inl (Fin.castLE hLM i))
        rw [single_left, single_right] at this
        simpa using this
      · have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j))
        rw [single_left, single_right] at this
        simp only [if_true] at this
        rw [this, if_neg (Ne.symm hij), if_neg hij]
    · intro i j hj
      constructor
      · have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl j)
        rw [single_left, emb_mul_right hLM, dif_neg (by omega)] at this
        simpa using this
      · have := key i i (Sum.inl j) (Sum.inl (Fin.castLE hLM i))
        rw [single_right, emb_mul_left hLM, dif_neg (by omega)] at this
        simpa using this.symm
    · intro i j
      constructor
      · have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inr j)
        rw [single_left, mul_emb_inr] at this
        simpa using this
      · have := key i i (Sum.inr j) (Sum.inl (Fin.castLE hLM i))
        rw [single_right, emb_mul_inr] at this
        simpa using this.symm
  · rintro ⟨⟨c, hc⟩, h2, h3⟩ A
    ext r col
    rcases r with i | i <;> rcases col with j | j
    · rw [emb_mul_left hLM, emb_mul_right hLM]
      by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
      · rw [dif_pos hi, dif_pos hj]
        have hc1 : ∀ k : Fin L, X (Sum.inl (Fin.castLE hLM k)) (Sum.inl j) =
            if k = ⟨j.1, hj⟩ then c else 0 := fun k => hc k ⟨j.1, hj⟩
        have hc2 : ∀ k : Fin L, X (Sum.inl i) (Sum.inl (Fin.castLE hLM k)) =
            if ⟨i.1, hi⟩ = k then c else 0 := fun k => hc ⟨i.1, hi⟩ k
        simp only [hc1, hc2, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      · rw [dif_pos hi, dif_neg hj]
        apply Finset.sum_eq_zero
        intro k _
        rw [(h2 k j (by omega)).1, mul_zero]
      · rw [dif_neg hi, dif_pos hj]
        symm
        apply Finset.sum_eq_zero
        intro k _
        rw [(h2 k i (by omega)).2, zero_mul]
      · rw [dif_neg hi, dif_neg hj]
    · rw [emb_mul_left hLM, mul_emb_inr]
      split_ifs
      · apply Finset.sum_eq_zero
        intro k _
        rw [(h3 k j).1, mul_zero]
      · rfl
    · rw [emb_mul_inr, emb_mul_right hLM]
      split_ifs
      · symm
        apply Finset.sum_eq_zero
        intro k _
        rw [(h3 k i).2, zero_mul]
      · rfl
    · rw [emb_mul_inr, mul_emb_inr]

end OMA.P_mo_290222

open OMA.S_mo_290222 OMA.P_mo_290222 in
/-- Commutator bookkeeping in `Module.End`, block-matrix supertrace computations, explicit
entry formulas for the block embedding, and direct rational arithmetic for the formulas. -/
theorem OMA.solution : type_of% @OMA.S_mo_290222.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro V _ _ ι LG LH cG cH JH hGG hHH hGH hGJ
    dsimp only
    simp only [← Module.End.mul_eq_comp] at hGG hHH hGH hGJ ⊢
    have c1 : ∀ m n : ℤ, (LG m - LH m) * LH n = LH n * (LG m - LH m) := by
      intro m n
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
      exact hGH m n
    have c2 : ∀ (a : ι) (m n : ℤ), (LG m - LH m) * JH a n = JH a n * (LG m - LH m) := by
      intro a m n
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
      exact hGJ a m n
    refine ⟨fun m n => ?_, fun a m n => ?_, fun m n => ?_, ?_, ?_⟩
    · rw [c1]
    · rw [c2]
    · have e : (LG m - LH m) * (LG n - LH n) - (LG n - LH n) * (LG m - LH m) =
          (LG m * LG n - LG n * LG m) - (LH m * LH n - LH n * LH m) -
            ((LG m * LH n - LH n * LG m) - (LH m * LH n - LH n * LH m)) +
            ((LG n * LH m - LH m * LG n) - (LH n * LH m - LH m * LH n)) := by
        noncomm_ring
      rw [e, sub_eq_zero.mpr (hGH m n), sub_eq_zero.mpr (hGH n m), hGG m n, hHH m n]
      have hs : ∀ x : ℚ, (cG - cH) / 12 * x = cG / 12 * x - cH / 12 * x := fun x => by ring
      split_ifs
      · rw [hs, sub_smul, smul_sub]; abel
      · simp only [zero_smul]
        rw [smul_sub]; abel
    · intro hH v hJ hLH hL0 m
      refine ⟨fun a n hn => ?_, fun n hn => ?_, ?_⟩
      · have := LinearMap.congr_fun (c2 a m n) v
        simp only [Module.End.mul_apply] at this
        rw [← this, hJ a n hn, map_zero]
      · have := LinearMap.congr_fun (c1 m n) v
        simp only [Module.End.mul_apply] at this
        rw [← this, hLH n hn, map_zero]
      · have := LinearMap.congr_fun (c1 m 0) v
        simp only [Module.End.mul_apply] at this
        rw [← this, hL0, map_smul]
    · intro hG hH d v hLH hH0 hG0
      constructor
      · rw [LinearMap.sub_apply, hG0, hH0, ← sub_smul]
        congr 1
        ring
      · constructor
        · intro h n hn
          have := h n hn
          rwa [LinearMap.sub_apply, hLH n hn, sub_zero] at this
        · intro h n hn
          rw [LinearMap.sub_apply, hLH n hn, h n hn, sub_zero]
  · -- Part 2
    intro M N pX pY pZ X Y Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases pX <;> cases pY <;> simp [superBracket] <;> first | noncomm_ring | abel
    · cases pX <;> cases pY <;> cases pZ <;> simp [superBracket] <;> first | noncomm_ring | abel
    · intro hX hY
      unfold superBracket
      rw [str_sub, str_smul, str_comm hX hY]
      ring
    · intro hX hY hZ
      have e1 := str_comm (homog_mul hX hZ) hY
      unfold superBracket
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, str_sub,
        str_smul, Matrix.mul_assoc] at e1 ⊢
      rw [e1]
      cases pX <;> cases pY <;> cases pZ <;> simp <;> ring
  · -- Part 3
    intro L M N hLM
    refine ⟨?_, ?_, commutant hLM⟩
    · intro A B h
      ext i j
      have := congrFun (congrFun h (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
      simpa [emb_ll] using this
    · intro A B
      refine ⟨emb_mul hLM A B, ?_, ?_⟩
      · simp only [isHomog, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun i j => rfl, fun j i => emb_r _ _ _⟩
      · rw [← emb_mul hLM]
        unfold superTrace
        simp only [emb_r, Finset.sum_const_zero, sub_zero]
        rw [sum_castLE hLM]
        · simp [Matrix.trace, emb_ll]
        · intro k hk
          simp [emb_ll, show ¬ k.1 < L by omega]
  · -- Part 3b
    intro M N X
    have hc : ∀ i : Fin M, Fin.castLE (le_refl M) i = i := fun i => Fin.ext rfl
    rw [commutant (le_refl M)]
    simp only [hc]
    constructor
    · rintro ⟨⟨c, hc'⟩, _, h3⟩
      refine ⟨c, X.toBlocks₂₂, ?_⟩
      ext r col
      rcases r with i | i <;> rcases col with j | j
      · simp [hc', Matrix.one_apply]
      · simp [(h3 i j).1]
      · simp [(h3 j i).2]
      · simp [Matrix.toBlocks₂₂]
    · rintro ⟨c, D, rfl⟩
      refine ⟨⟨c, fun i j => ?_⟩, fun i j hj => absurd j.2 (by omega), fun i j => ?_⟩
      · simp [Matrix.one_apply]
      · simp
  · -- Part 4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M N hM
      unfold casimirGLMN
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp; ring
      · intro b _ hb
        have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · intro M N hN
      unfold casimirGLMN
      rw [Finset.sum_eq_single (f := fun j : Fin N => (if j.1 = N - 1 then (-1 : ℚ) else 0) *
        ((if j.1 = N - 1 then (-1 : ℚ) else 0) + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ)))
        ⟨N - 1, by omega⟩]
      · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, if_true]
        rw [Nat.cast_sub hN]
        push_cast
        ring
      · intro b _ hb
        have : b.1 ≠ N - 1 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · intro M N hM hN
      unfold casimirGLMN u1Charge
      rw [Finset.sum_eq_single (f := fun i : Fin M => (if i.1 = 0 then (1 : ℚ) else 0) *
        ((if i.1 = 0 then (1 : ℚ) else 0) + (M : ℚ) - (N : ℚ) - 1 - 2 * (i.1 : ℚ)))
        ⟨0, by omega⟩,
        Finset.sum_eq_single (f := fun j : Fin N => (if j.1 = N - 1 then (-1 : ℚ) else 0) *
        ((if j.1 = N - 1 then (-1 : ℚ) else 0) + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ)))
        ⟨N - 1, by omega⟩,
        Finset.sum_eq_single (f := fun i : Fin M => (if i.1 = 0 then (1 : ℚ) else 0))
        ⟨0, by omega⟩,
        Finset.sum_eq_single (f := fun j : Fin N => (if j.1 = N - 1 then (-1 : ℚ) else 0))
        ⟨N - 1, by omega⟩]
      · simp only [if_true]
        rw [Nat.cast_sub hN]
        push_cast
        constructor <;> ring
      all_goals first
        | (intro b _ hb
           first
            | (have : b.1 ≠ N - 1 := fun h => hb (Fin.ext h); simp [this])
            | (have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]))
        | simp
    · intro M N k lam ν hMN hk hkMN
      unfold confDimUMN
      field_simp
      ring
    · intro k q hk hk1
      constructor
      · simp only [confDimUMN, casimirGLMN, u1Charge]
        simp
        field_simp
        try ring
      · simp [centralChargeUMN]
    · intro M N k lam ν n
      refine ⟨?_, ?_, ?_⟩
      · simp only [centralChargeUMN, Nat.cast_zero, sub_zero]
        ring
      · simp [cosetConfDim]
      · simp [cosetConfDim, confDimUMN, casimirGLMN, u1Charge]

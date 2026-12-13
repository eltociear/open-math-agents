import OMAStatements.S_mo_222107
import Mathlib
open OMA.S_mo_222107

/-- BGG reciprocity plus the Verma embedding bound give projective → dominant; the sl₂ relations,
the shift embedding and the explicit witness are checked coordinatewise by case analysis and `ring`/`omega`. -/
theorem OMA.solution : type_of% @OMA.S_mo_222107.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ I D
    have key : ∀ lam : Λ, VermaIsProjective D lam → IsDominant D lam := by
      intro lam h i hi
      have h1 := h (D.dotRefl i lam) (D.dotRefl_ne_of_neg lam i hi)
      have h2 := D.verma_embed lam i hi
      rw [D.bgg_reciprocity] at h1
      omega
    refine ⟨key, ?_, ?_⟩
    · intro lam
      constructor
      · intro h μ hμ
        rw [← D.bgg_reciprocity]
        exact h μ hμ
      · intro h μ hμ
        rw [D.bgg_reciprocity]
        exact h μ hμ
    · intro hyp lam
      constructor
      · exact key lam
      · intro hd μ hμ
        rw [D.bgg_reciprocity]
        by_contra hne
        exact hyp μ lam (Nat.pos_of_ne_zero hne) hμ hd
  · intro μ v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      simp only [seqBracket, sl2H, sl2E, seqSmul, Int.ofNat_eq_natCast]
      push_cast
      ring
    · funext k
      cases k with
      | zero => simp [seqBracket, sl2H, sl2F, seqSmul]
      | succ j =>
        simp only [seqBracket, sl2H, sl2F, seqSmul, Int.ofNat_eq_natCast]
        push_cast
        ring
    · funext k
      cases k with
      | zero => simp [seqBracket, sl2H, sl2E, sl2F]
      | succ j =>
        simp only [seqBracket, sl2H, sl2E, sl2F, Int.ofNat_eq_natCast]
        push_cast
        ring
  · intro lam hlam
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (-(lam + 1)).toNat = m := ⟨_, rfl⟩
    have hm' : (m : ℤ) = -(lam + 1) := by omega
    have hmpos : 0 < m := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro v₁ v₂ h
      funext k
      have h1 := congrFun h (k + m)
      simp only [vermaEmbed, hm] at h1
      rw [if_neg (by omega), if_neg (by omega)] at h1
      have e : k + m - m = k := by omega
      rw [e] at h1
      exact h1
    · funext k
      simp only [vermaEmbed, pbwBasis, hm]
      split_ifs with h1 h2 h3 <;> first | rfl | omega
    · intro v
      refine ⟨?_, ?_, ?_⟩
      · funext k
        simp only [vermaEmbed, sl2H, hm]
        by_cases h : k < m
        · rw [if_pos h, if_pos h]; simp
        · rw [if_neg h, if_neg h]
          congr 1
          simp only [Int.ofNat_eq_natCast]
          omega
      · funext k
        cases k with
        | zero =>
          simp only [vermaEmbed, sl2F, hm]
          rw [if_pos hmpos]
        | succ j =>
          simp only [vermaEmbed, sl2F, hm]
          rcases Nat.lt_trichotomy (j + 1) m with h | h | h
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg (by omega), if_pos (by omega)]
            have e : j + 1 - m = 0 := by omega
            rw [e]
          · rw [if_neg (by omega), if_neg (by omega)]
            have e : j + 1 - m = (j - m) + 1 := by omega
            rw [e]
      · funext k
        simp only [vermaEmbed, sl2E, hm]
        rcases Nat.lt_trichotomy (k + 1) m with h | h | h
        · rw [if_pos (by omega), if_pos h]; simp
        · rw [if_pos (by omega)]
          have e : (-lam - 2 - Int.ofNat k) = 0 := by
            simp only [Int.ofNat_eq_natCast]
            omega
          rw [e]; simp
        · rw [if_neg (by omega), if_neg (by omega)]
          have e : k + 1 - m = k - m + 1 := by omega
          rw [e]
          congr 1
          simp only [Int.ofNat_eq_natCast]
          have e2 : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := by omega
          push_cast
          rw [e2, hm']
          ring
  · intro lam μ k hlam hk h
    have h1 : Int.ofNat (k - 1 + 1) * (μ - Int.ofNat (k - 1)) * (if k - 1 + 1 = k then 1 else 0) = 0 :=
      congrFun h (k - 1)
    rw [if_pos (by omega)] at h1
    simp only [Int.ofNat_eq_natCast, mul_one] at h1 ⊢
    rcases mul_eq_zero.mp h1 with h2 | h2
    · omega
    · intro heq
      omega
  · have key : ∀ lam : Int, VermaIsProjective sl2BGGData lam ↔ -1 ≤ lam := by
      intro lam
      constructor
      · intro h
        by_contra hc
        have h1 : (if (-lam - 2) = lam ∨ (0 ≤ (-lam - 2) ∧ lam = -(-lam - 2) - 2) then 1 else 0 : Nat) = 0 :=
          h (-lam - 2) (by omega)
        rw [if_pos (Or.inr ⟨by omega, by omega⟩)] at h1
        exact absurd h1 (by decide)
      · intro h μ hμ
        show (if μ = lam ∨ (0 ≤ μ ∧ lam = -μ - 2) then 1 else 0 : Nat) = 0
        rw [if_neg]
        rintro (h1 | ⟨h1, h2⟩)
        · exact hμ h1
        · omega
    refine ⟨?_, key, (key 0).2 (by omega), (key (-1)).2 (by omega), ?_⟩
    · intro lam
      constructor
      · intro h
        have h1 : ¬ (lam + 1 < 0) := h ()
        omega
      · intro h i
        show ¬ (lam + 1 < 0)
        omega
    · intro h
      have := (key (-2)).1 h
      omega

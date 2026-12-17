import OMAStatements.S_mo_373884
import Mathlib

namespace OMA.P_mo_373884
open OMA.S_mo_373884

theorem prefix_eq {c : Nat} (f : Fin c → Nat) (k : Nat) (hk : k ≤ c) :
    finSumPrefix f k hk = ∑ i : Fin k, f (Fin.castLE hk i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [finSumPrefix, ih, Fin.sum_univ_castSucc]; rfl

theorem finSum_eq {c : Nat} (f : Fin c → Nat) : finSum f = ∑ i, f i := by
  rw [finSum, prefix_eq]; rfl

theorem exists_below {c : Nat} (g : Fin c → Nat) :
    ∀ N, N ≤ ∑ i, g i → ∃ β : Fin c → Nat, (∀ i, β i ≤ g i) ∧ ∑ i, β i = N := by
  intro N
  induction N with
  | zero => exact fun _ => ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ N ih =>
    intro hN
    obtain ⟨β, hle, hsum⟩ := ih (by omega)
    have hlt : ∑ i, β i < ∑ i, g i := by omega
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    refine ⟨Function.update β i (β i + 1), ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, hle j]
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
      have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
      rw [Finset.sdiff_singleton_eq_erase]
      omega

theorem lb_ext {c : Nat} {e f : LocalBasis c} (h : e.exp = f.exp) : e = f := by
  cases e; cases f; simp_all

theorem sm_ext {c n : Nat} {a b : SymMonomial c n} (h : a.deg = b.deg) : a = b := by
  cases a; cases b; simp_all

end OMA.P_mo_373884

open OMA.S_mo_373884 OMA.P_mo_373884 in
/-- An inverse monomial survives some degree-N monomial iff N ≤ Σ(eᵢ-1) (build β greedily);
shifting exponents by one identifies layers with Sym^n monomials; degree-0/1 monomials are
zero/standard basis vectors; constant exponents m+1 give infinitely many basis elements. -/
theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c N e
    unfold inFiltration excessDeg
    rw [finSum_eq]
    constructor
    · intro h
      by_contra hlt
      obtain ⟨β, hle, hsum⟩ := exists_below (fun i => e.exp i - 1) N (by omega)
      have := h β (by rw [finSum_eq]; exact hsum)
      unfold monomialAct at this
      rw [dif_pos (fun i => by have := hle i; have := e.pos i; simp at *; omega)] at this
      cases this
    · intro hlt β hβ
      rw [finSum_eq] at hβ
      unfold monomialAct
      rw [dif_neg]
      intro hall
      have : ∑ i, β i ≤ ∑ i, (e.exp i - 1) :=
        Finset.sum_le_sum (fun i _ => by have := hall i; omega)
      omega
  · intro c n e
    apply Subtype.ext
    apply lb_ext
    funext i
    simp only [ofSym, toSym]
    have := e.1.pos i
    omega
  · intro c n a
    apply sm_ext
    funext i
    simp [ofSym, toSym]
  · intro c a b
    apply sm_ext
    have ha := a.total
    have hb := b.total
    rw [finSum_eq, Finset.sum_eq_zero_iff] at ha hb
    funext i
    rw [ha i (Finset.mem_univ _), hb i (Finset.mem_univ _)]
  · intro c a
    have h := a.total
    rw [finSum_eq] at h
    obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, a.deg i ≠ 0 := by
      by_contra hc
      push_neg at hc
      rw [Finset.sum_eq_zero hc] at h
      exact absurd h (by norm_num)
    refine ⟨i, ?_⟩
    funext j
    have hle : a.deg i ≤ 1 := by
      have := Finset.single_le_sum (f := a.deg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    unfold normalGen
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp only [hj, if_false]
      have : a.deg i + a.deg j ≤ 1 := by
        have hs : ∑ x ∈ {i, j}, a.deg x ≤ ∑ x, a.deg x :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair (Ne.symm hj)] at hs
        omega
      omega
  · intro c i j h
    have := congrFun h i
    simp only [normalGen, if_true] at this
    by_contra hij
    rw [if_neg hij] at this
    exact absurd this (by norm_num)
  · intro c hc
    refine ⟨fun m => ⟨fun _ => m + 1, fun _ => by omega⟩, ?_⟩
    intro m n h
    have := congrFun (congrArg LocalBasis.exp h) ⟨0, hc⟩
    simp at this
    exact this

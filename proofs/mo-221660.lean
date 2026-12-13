import OMAStatements.S_mo_221660
import Mathlib

namespace OMA.P_mo_221660

open OMA.S_mo_221660

variable {A : Type*} [Ring A]

theorem exists_of_ne (M N : ℕ → ℕ → A) (i j : ℕ) (h : coneMul M N i j ≠ 0) :
    ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  show ∑ᶠ k : ℕ, M i k * N k j = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  by_cases hk : M i k = 0
  · rw [hk, zero_mul]
  · rw [hc k hk, mul_zero]

theorem cone_mul (M N : ℕ → ℕ → A) (hM : IsConeMatrix M) (hN : IsConeMatrix N) :
    IsConeMatrix (coneMul M N) := by
  constructor
  · intro i
    apply Set.Finite.subset
      (Set.Finite.biUnion (t := fun k => {j : ℕ | N k j ≠ 0}) (hM.1 i) (fun k _ => hN.1 k))
    intro j hj
    obtain ⟨k, h1, h2⟩ := exists_of_ne M N i j hj
    exact Set.mem_biUnion (show k ∈ {k : ℕ | M i k ≠ 0} from h1) h2
  · intro j
    apply Set.Finite.subset
      (Set.Finite.biUnion (t := fun k => {i : ℕ | M i k ≠ 0}) (hN.2 j) (fun k _ => hM.2 k))
    intro i hi
    obtain ⟨k, h1, h2⟩ := exists_of_ne M N i j hi
    exact Set.mem_biUnion (show k ∈ {k : ℕ | N k j ≠ 0} from h2) h1

theorem fin_right (M N : ℕ → ℕ → A) (hM : IsConeMatrix M) (hN : IsFinSupp N) :
    IsFinSupp (coneMul M N) := by
  apply Set.Finite.subset
    (Set.Finite.biUnion (t := fun p : ℕ × ℕ => {i : ℕ | M i p.1 ≠ 0} ×ˢ ({p.2} : Set ℕ)) hN
      (fun p _ => (hM.2 p.1).prod (Set.finite_singleton _)))
  rintro ⟨i, j⟩ hp
  obtain ⟨k, h1, h2⟩ := exists_of_ne M N i j hp
  exact Set.mem_biUnion (show (k, j) ∈ {p : ℕ × ℕ | N p.1 p.2 ≠ 0} from h2)
    (Set.mk_mem_prod h1 rfl)

theorem fin_left (M N : ℕ → ℕ → A) (hM : IsConeMatrix M) (hN : IsFinSupp N) :
    IsFinSupp (coneMul N M) := by
  apply Set.Finite.subset
    (Set.Finite.biUnion (t := fun p : ℕ × ℕ => ({p.1} : Set ℕ) ×ˢ {j : ℕ | M p.2 j ≠ 0}) hN
      (fun p _ => (Set.finite_singleton _).prod (hM.1 p.2)))
  rintro ⟨i, j⟩ hp
  obtain ⟨k, h1, h2⟩ := exists_of_ne N M i j hp
  exact Set.mem_biUnion (show (i, k) ∈ {p : ℕ × ℕ | N p.1 p.2 ≠ 0} from h1)
    (Set.mk_mem_prod rfl h2)

theorem shift_cone : IsConeMatrix (shift A) := by
  constructor
  · intro i
    apply (Set.finite_singleton (i + 1)).subset
    intro j hj
    by_contra hne
    have hne' : ¬ j = i + 1 := hne
    exact hj (by simp only [shift, if_neg hne'])
  · intro j
    apply (Set.finite_le_nat j).subset
    intro i hi
    show i ≤ j
    by_contra hne
    have hne' : ¬ j = i + 1 := by omega
    exact hi (by simp only [shift, if_neg hne'])

theorem shiftT_cone : IsConeMatrix (shiftT A) := by
  constructor
  · intro i
    apply (Set.finite_le_nat i).subset
    intro j hj
    show j ≤ i
    by_contra hne
    have hne' : ¬ i = j + 1 := by omega
    exact hj (by simp only [shiftT, if_neg hne'])
  · intro j
    apply (Set.finite_singleton (j + 1)).subset
    intro i hi
    by_contra hne
    have hne' : ¬ i = j + 1 := hne
    exact hi (by simp only [shiftT, if_neg hne'])

theorem mul1 : coneMul (shift A) (shiftT A) = coneOne A := by
  funext i j
  show ∑ᶠ k : ℕ, shift A i k * shiftT A k j = coneOne A i j
  rw [finsum_eq_single _ (i + 1) (fun k hk => by simp only [shift]; rw [if_neg hk, zero_mul])]
  simp [shift, shiftT, coneOne]

theorem mul2 (i j : ℕ) :
    coneMul (shiftT A) (shift A) i j = if i = j ∧ i ≠ 0 then 1 else 0 := by
  show ∑ᶠ k : ℕ, shiftT A i k * shift A k j = _
  cases i with
  | zero =>
    rw [finsum_eq_zero_of_forall_eq_zero (fun k => by simp [shiftT])]
    simp
  | succ i =>
    rw [finsum_eq_single _ i (fun k hk => by
      have hne : ¬ (i + 1 = k + 1) := by omega
      simp only [shiftT]; rw [if_neg hne, zero_mul])]
    by_cases h : j = i + 1
    · subst h; simp [shiftT, shift]
    · have h' : ¬ (i + 1 = j) := fun e => h e.symm
      simp [shiftT, shift, h, h']

theorem fin_diff :
    IsFinSupp (fun i j => coneOne A i j - coneMul (shiftT A) (shift A) i j) := by
  apply (Set.finite_singleton ((0, 0) : ℕ × ℕ)).subset
  rintro ⟨i, j⟩ hp
  by_contra hne
  apply hp
  show coneOne A i j - coneMul (shiftT A) (shift A) i j = 0
  rw [mul2]
  by_cases hij : i = j
  · subst hij
    have hi : i ≠ 0 := by
      intro h0
      subst h0
      exact hne rfl
    simp [coneOne, hi]
  · simp [coneOne, hij]

end OMA.P_mo_221660

/-- Supports of products lie in finite unions of supports; the shift products are computed by finsum_eq_single, differing only at entry (0,0). -/
theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  refine ⟨OMA.P_mo_221660.cone_mul, ?_, OMA.P_mo_221660.shift_cone, OMA.P_mo_221660.shiftT_cone,
    OMA.P_mo_221660.mul1, OMA.P_mo_221660.fin_diff, ?_⟩
  · intro M N hM hN
    exact ⟨OMA.P_mo_221660.fin_right M N hM hN, OMA.P_mo_221660.fin_left M N hM hN⟩
  · intro hnt h
    have h0 := congrFun (congrFun h 0) 0
    rw [OMA.P_mo_221660.mul1, OMA.P_mo_221660.mul2] at h0
    simp [OMA.S_mo_221660.coneOne] at h0

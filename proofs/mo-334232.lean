import OMAStatements.S_mo_334232
import Mathlib

namespace OMA.P_mo_334232
open OMA.S_mo_334232

theorem finSum_eq (n : Nat) (f : Fin n → Int) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

theorem triple (r : Nat) (g : Fin r × Fin r × Fin r → Int) :
    finSum r (fun a => finSum r (fun b => finSum r (fun c => g (a, b, c)))) = ∑ z, g z := by
  simp only [finSum_eq, Fintype.sum_prod_type]

theorem trace1 (r : Nat) (dual : Fin r → Fin r) :
    wrtTrace r (matMul r (hypInv1 r dual) (matId r)) = ∑ a, if dual a = a then 1 else 0 := by
  simp only [wrtTrace, matMul, finSum_eq, hypInv1, matId]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem traceId (r : Nat) : wrtTrace r (matId r) = ∑ _a : Fin r, (1 : Int) := by
  simp [wrtTrace, finSum_eq, matId]

theorem trace2 (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat) :
    spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) =
      ∑ x : Fin r × Fin r × Fin r,
        if (dual x.1, dual x.2.1, dual x.2.2) = x ∧ N x.1 x.2.1 x.2.2 = 1 then 1 else 0 := by
  unfold spineTrace spineMul
  rw [triple r (fun x => finSum r (fun a => finSum r (fun b => finSum r (fun c =>
    hypInv2 r dual N x (a, b, c) * spineId r N (a, b, c) x))))]
  apply Finset.sum_congr rfl; intro x _
  rw [triple r (fun z => hypInv2 r dual N x z * spineId r N z x)]
  rw [Finset.sum_eq_single x]
  · simp only [hypInv2, spineId]; split_ifs <;> simp_all
  · intro z _ hz; simp [spineId, hz]
  · simp

theorem traceS (r : Nat) (N : Fin r → Fin r → Fin r → Nat) :
    spineTrace r (spineId r N) =
      ∑ x : Fin r × Fin r × Fin r, if N x.1 x.2.1 x.2.2 = 1 then 1 else 0 := by
  unfold spineTrace
  rw [triple r (fun x => spineId r N x x)]
  simp [spineId]

end OMA.P_mo_334232

open OMA.S_mo_334232 OMA.P_mo_334232 in
/-- Traces count fixed points of the involution among (admissible) basis states: the unit
(resp. (e,e,e)) is fixed and a non-self-dual a (resp. (a, a*, e)) is moved; with trivial
duality the involution is the identity; Z/3 fusion rules give the witness. -/
theorem OMA.solution : type_of% @OMA.S_mo_334232.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r dual N hF ⟨a, ha⟩
    obtain ⟨hinv, ⟨e, he, hN⟩, _⟩ := hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [trace1]
      calc (1 : Int) = if dual e = e then 1 else 0 := by simp [he]
        _ ≤ _ := Finset.single_le_sum (f := fun a => if dual a = a then (1:Int) else 0)
              (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ e)
    · rw [trace1, traceId]
      apply Finset.sum_lt_sum
      · intro i _; split_ifs <;> norm_num
      · exact ⟨a, Finset.mem_univ _, by simp [ha]⟩
    · rw [trace2]
      have hee : N e e e = 1 := by rw [hN]; simp [he]
      calc (1 : Int) = if (dual (e, e, e).1, dual (e, e, e).2.1, dual (e, e, e).2.2) = (e, e, e) ∧
              N (e, e, e).1 (e, e, e).2.1 (e, e, e).2.2 = 1 then 1 else 0 := by simp [he, hee]
        _ ≤ _ := Finset.single_le_sum
              (f := fun x : Fin r × Fin r × Fin r =>
                if (dual x.1, dual x.2.1, dual x.2.2) = x ∧ N x.1 x.2.1 x.2.2 = 1 then (1:Int) else 0)
              (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
    · rw [trace2, traceS]
      apply Finset.sum_lt_sum
      · intro i _; split_ifs <;> simp_all
      · refine ⟨(a, dual a, e), Finset.mem_univ _, ?_⟩
        have h1 : N a (dual a) e = 1 := by rw [hN]; simp
        simp [h1, ha]
  · intro r dual N hF hd
    have hdual : dual = id := funext hd
    subst hdual
    refine ⟨?_, ?_⟩
    · intro U
      simp only [wrtTrace, matMul, finSum_eq, hypInv1, id]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro U hU
      have : hypInv2 r id N = spineId r N := by
        funext x y; simp [hypInv2, spineId]
      rw [this, hU]
  · refine ⟨fun a => -a, fun a b c => if a + b + c = 0 then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isFusionData; decide +kernel
    all_goals decide +kernel

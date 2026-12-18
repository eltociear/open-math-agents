import OMAStatements.S_mo_152127
import Mathlib
namespace OMA.P_mo_152127
open OMA.S_mo_152127

lemma tam_of (p : Nat) (hp : Nat.Prime p) (h5 : 5 ≤ p) (f : KodairaFiber) :
    p ∣ tamagawaOf f ↔ ∃ n hn, f = .multSplit n hn ∧ p ∣ n := by
  have small : ∀ v : Nat, 1 ≤ v → v ≤ 4 → ¬ p ∣ v := fun v h1 h4 hd =>
    absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  cases f with
  | multSplit n hn => simp [tamagawaOf, hn]
  | good => simp only [tamagawaOf]; simpa using small 1 le_rfl (by norm_num)
  | multNonsplit n hn =>
    simp only [tamagawaOf, reduceCtorEq, false_and, exists_false, iff_false]
    split_ifs
    · exact small 2 (by norm_num) (by norm_num)
    · exact small 1 le_rfl (by norm_num)
  | addII => simp only [tamagawaOf]; simpa using small 1 le_rfl (by norm_num)
  | addIII => simp only [tamagawaOf]; simpa using small 2 (by norm_num) (by norm_num)
  | addIV s =>
    simp only [tamagawaOf, reduceCtorEq, false_and, exists_false, iff_false]
    split_ifs
    · exact small 3 (by norm_num) (by norm_num)
    · exact small 1 le_rfl (by norm_num)
  | addI0Star r =>
    simp only [tamagawaOf, reduceCtorEq, false_and, exists_false, iff_false]
    split
    · exact small 1 le_rfl (by norm_num)
    · exact small 2 (by norm_num) (by norm_num)
    · exact small 4 (by norm_num) (by norm_num)
  | addInStar s =>
    simp only [tamagawaOf, reduceCtorEq, false_and, exists_false, iff_false]
    split_ifs
    · exact small 4 (by norm_num) (by norm_num)
    · exact small 2 (by norm_num) (by norm_num)
  | addIVStar s =>
    simp only [tamagawaOf, reduceCtorEq, false_and, exists_false, iff_false]
    split_ifs
    · exact small 3 (by norm_num) (by norm_num)
    · exact small 1 le_rfl (by norm_num)
  | addIIIStar => simp only [tamagawaOf]; simpa using small 2 (by norm_num) (by norm_num)
  | addIIStar => simp only [tamagawaOf]; simpa using small 1 le_rfl (by norm_num)

lemma inList_iff {α : Type} (x : α) (l : List α) : InList x l ↔ x ∈ l := by
  induction l with
  | nil => simp [InList]
  | cons y ys ih => simp [InList, ih]

lemma tam_prod (p : Nat) (hp : Nat.Prime p) (h5 : 5 ≤ p) (fs : List KodairaFiber) :
    p ∣ tamagawaProd fs ↔ ∃ n hn, InList (.multSplit n hn) fs ∧ p ∣ n := by
  induction fs with
  | nil =>
    simp only [tamagawaProd, Nat.dvd_one, InList, false_and, exists_false, iff_false]
    omega
  | cons f fs ih =>
    simp only [tamagawaProd, InList]
    rw [hp.dvd_mul, tam_of p hp h5, ih]
    constructor
    · rintro (⟨n, hn, rfl, h⟩ | ⟨n, hn, h1, h2⟩)
      · exact ⟨n, hn, Or.inl rfl, h⟩
      · exact ⟨n, hn, Or.inr h1, h2⟩
    · rintro ⟨n, hn, (h1 | h1), h2⟩
      · exact Or.inl ⟨n, hn, h1.symm, h2⟩
      · exact Or.inr ⟨n, hn, h1, h2⟩

end OMA.P_mo_152127

open OMA.S_mo_152127 OMA.P_mo_152127 in
/-- For p ≥ 5 every non-split-multiplicative fiber has Tamagawa number ≤ 4, so p divides the
product exactly when it divides some split-multiplicative index n. -/
theorem OMA.solution : type_of% @OMA.S_mo_152127.main := by
  intro p fibers hpr h5
  have hp : Nat.Prime p := by
    refine Nat.prime_iff.mpr ⟨by omega, ?_, hpr.2⟩
    rw [Nat.isUnit_iff]; omega
  have key := tam_prod p hp h5 fibers
  have h1 : ¬ (p ∣ tamagawaProd fibers) ↔
      ∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → ¬ (p ∣ n) := by
    rw [key]; push Not; rfl
  refine ⟨h1, fun h => h1.mpr fun n hn hin hd => ?_, fun h => h1.mpr fun n hn hin _ => ?_⟩
  · have := Nat.le_of_dvd (by omega) hd
    have := h n hn hin
    omega
  · exact h _ hin trivial

import OMAStatements.S_mo_181472
import Mathlib

namespace OMA.Sol181472
open OMA.S_mo_181472

theorem disc_zero {K : Type} [Field K] (lam : Vec5 K) (a b : K)
    (h : pencilDiscriminant lam a b = 0) : ∃ i : Fin 5, a + b * lam i = 0 := by
  unfold pencilDiscriminant at h
  simp only [mul_eq_zero] at h
  rcases h with ((((h | h) | h) | h) | h)
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

theorem disc_root {K : Type} [Field K] (lam : Vec5 K) (k : Fin 5) :
    pencilDiscriminant lam (-lam k) 1 = 0 := by
  unfold pencilDiscriminant
  fin_cases k <;> simp

theorem part1 {K : Type} [Field K] (lam : Vec5 K) :
    HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam := by
  classical
  constructor
  · rintro ⟨r, hnz, hroot, hdet⟩
    have hb : ∀ k, (r k).2 ≠ 0 := by
      intro k hk
      obtain ⟨i, hi⟩ := disc_zero lam _ _ (hroot k)
      rw [hk, zero_mul, add_zero] at hi
      rcases hnz k with h | h
      · exact h hi
      · exact h hk
    let v : Fin 5 → K := fun k => -(r k).1 / (r k).2
    have hv : ∀ k, ∃ i, v k = lam i := by
      intro k
      obtain ⟨i, hi⟩ := disc_zero lam _ _ (hroot k)
      refine ⟨i, ?_⟩
      simp only [v]
      rw [div_eq_iff (hb k)]
      linear_combination -hi
    have hinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      apply hdet i j hne
      simp only [v] at hij
      rw [div_eq_div_iff (hb i) (hb j)] at hij
      linear_combination -hij
    intro i j hij heq
    have hsub : Finset.univ.image v ⊆ Finset.univ.image lam := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨i', hi'⟩ := hv k
      exact ⟨i', hi'.symm⟩
    have h1 : (Finset.univ.image v).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have h2 : (Finset.univ.image lam).card < 5 := by
      have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin 5))) (f := lam)
      have hne : (Finset.univ.image lam).card ≠ (Finset.univ : Finset (Fin 5)).card := by
        intro hc
        rw [Finset.card_image_iff] at hc
        exact hij (hc (Finset.mem_univ _) (Finset.mem_univ _) heq)
      simp at hle hne
      omega
    have := Finset.card_le_card hsub
    omega
  · intro hd
    refine ⟨fun k => (-lam k, 1), fun k => Or.inr one_ne_zero, fun k => disc_root lam k, ?_⟩
    intro i j hij
    have := hd i j hij
    intro h
    apply this
    simp at h
    linear_combination -h

theorem minor_eq {K : Type} [Field K] (lam x : Vec5 K) (i j : Fin 5) :
    jacobianMinor lam x i j = 4 * (x i * x j * (lam j - lam i)) := by
  unfold jacobianMinor; ring

theorem q0_sum {K : Type} [Field K] (x : Vec5 K) : quadric0 x = ∑ j : Fin 5, x j * x j := by
  simp [quadric0, Fin.sum_univ_five]

theorem part2 {K : Type} [Field K] (lam : Vec5 K) (h2 : (2 : K) ≠ 0)
    (hd : PairwiseDistinct lam) : IsSmoothBaseLocus lam := by
  intro x ⟨⟨i, hi⟩, hq0, _⟩
  by_contra hns
  have hall : ∀ a b, jacobianMinor lam x a b = 0 := by
    intro a b; by_contra h; exact hns ⟨a, b, h⟩
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hz : ∀ j, j ≠ i → x j = 0 := by
    intro j hj
    have := hall i j
    rw [minor_eq] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h4
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hi
      · exact h
    · exact absurd (sub_eq_zero.1 h) (hd j i hj)
  rw [q0_sum, Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)] at hq0
  exact hi (mul_self_eq_zero.1 hq0)

theorem part3 {K : Type} [Field K] (lam : Vec5 K) (iota : K) (hι : iota * iota = -1)
    (hs : IsSmoothBaseLocus lam) : PairwiseDistinct lam := by
  intro i j hij heq
  let x : Vec5 K := fun k => if k = i then 1 else if k = j then iota else 0
  have hxi : x i = 1 := by simp [x]
  have hxj : x j = iota := by simp [x, Ne.symm hij]
  have hxo : ∀ k, k ≠ i → k ≠ j → x k = 0 := by
    intro k h1 h2; simp [x, h1, h2]
  have hq0 : quadric0 x = 0 := by
    rw [q0_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero]
    · rw [hxi, hxj, hι]; ring
    · intro k hk
      simp only [Finset.mem_erase] at hk
      rw [hxo k hk.2.1 hk.1, mul_zero]
  have hq1 : quadric1 lam x = 0 := by
    have : quadric1 lam x = ∑ k : Fin 5, lam k * (x k * x k) := by
      simp [quadric1, Fin.sum_univ_five]
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero]
    · rw [hxi, hxj, hι, heq]; ring
    · intro k hk
      simp only [Finset.mem_erase] at hk
      rw [hxo k hk.2.1 hk.1, mul_zero, mul_zero]
  obtain ⟨a, b, hab⟩ := hs x ⟨⟨i, by rw [hxi]; exact one_ne_zero⟩, hq0, hq1⟩
  apply hab
  rw [minor_eq]
  by_cases hab' : a = b
  · subst hab'; ring
  by_cases ha : x a = 0
  · rw [ha]; ring
  by_cases hb : x b = 0
  · rw [hb]; ring
  have ha' : a = i ∨ a = j := by
    by_contra h; push Not at h; exact ha (hxo a h.1 h.2)
  have hb' : b = i ∨ b = j := by
    by_contra h; push Not at h; exact hb (hxo b h.1 h.2)
  have : lam a = lam b := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl
  rw [this]; ring

end OMA.Sol181472

open OMA.Sol181472 in
/-- Roots of the discriminant are (-λ_k : 1), so 5 distinct roots ↔ distinct λ; with distinct λ
every base-locus point has a nonzero minor, and λ_i = λ_j gives the singular point e_i + ι e_j. -/
theorem OMA.solution : type_of% @OMA.S_mo_181472.main := by
  refine ⟨fun K _ lam => part1 lam, fun K _ lam h2 h => part2 lam h2 ((part1 lam).1 h), ?_, ?_⟩
  · intro K _ lam iota h2 hι
    have e : OMA.S_mo_181472.IsSmoothBaseLocus lam ↔ OMA.S_mo_181472.PairwiseDistinct lam :=
      ⟨part3 lam iota hι, part2 lam h2⟩
    exact ⟨e.trans (part1 lam).symm, e⟩
  · have hd : OMA.S_mo_181472.PairwiseDistinct OMA.S_mo_181472.smoothLamQ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_181472.smoothLamQ]
    refine ⟨⟨(part1 _).2 hd, part2 _ (by norm_num) hd⟩, ?_⟩
    intro K _ iota h2 hι hs
    have := part3 _ iota hι hs (0 : Fin 5) 1 (by decide)
    exact this (by simp [OMA.S_mo_181472.singularLam])

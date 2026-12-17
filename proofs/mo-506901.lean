import OMAStatements.S_mo_506901
import Mathlib

namespace OMA.P_mo_506901
open OMA.S_mo_506901

theorem sumFinInt_eq : ∀ (n : Nat) (f : Fin n → Int), sumFinInt n f = ∑ i, f i
  | 0, f => by simp [sumFinInt]
  | n + 1, f => by rw [sumFinInt, sumFinInt_eq n, Fin.sum_univ_castSucc]

theorem sumFinNat_eq : ∀ (n : Nat) (f : Fin n → Nat), sumFinNat n f = ∑ i, f i
  | 0, f => by simp [sumFinNat]
  | n + 1, f => by rw [sumFinNat, sumFinNat_eq n, Fin.sum_univ_castSucc]

theorem sumFinR_eq {R : Type} [CommRing R] : ∀ (n : Nat) (f : Fin n → R), sumFinR n f = ∑ i, f i
  | 0, f => by simp [sumFinR]
  | n + 1, f => by rw [sumFinR, sumFinR_eq n, Fin.sum_univ_castSucc]

theorem sum_dec {d : Nat} (e : Fin (d + 1) → Nat) (r : Fin (d + 1)) (h : e r ≠ 0) :
    (∑ j, (fun j => if j = r then e r - 1 else e j) j) + 1 = ∑ j, e j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
  have : (Finset.univ.erase r).sum e = ∑ x ∈ Finset.univ.erase r, e x := rfl
  omega

end OMA.P_mo_506901

open OMA.S_mo_506901 OMA.P_mo_506901 in
/-- Direct computation: cocycle identities by funext/split_ifs, weight arguments by subsingleton spaces,
Euler-map facts by evaluating at the constant monomial, chart identities entrywise, and the Chern-root
obstruction by Cauchy-Schwarz. -/
theorem OMA.solution : type_of% @OMA.S_mo_506901.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d lam mu r s t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sumFinInt_eq]
      simp [lineBundleCocycle, Finset.sum_sub_distrib]
    · funext j; simp [lineBundleCocycle]
    · funext j; simp only [laurentMul, lineBundleCocycle]; ring
    · funext j; simp only [laurentInv, lineBundleCocycle]; ring
    · funext j; simp only [laurentMul, lineBundleCocycle]; split_ifs <;> ring
  · intro R _ d φ w v
    by_cases hw : w = 1
    · subst hw
      have hs : Subsingleton ((gradedPow (weightRep R 0) (d + 1)).space 1) := by
        show Subsingleton (Fin (d + 1) → (if (1 : Int) = 0 then R else Unit))
        rw [if_neg (by decide)]
        infer_instance
      rw [Subsingleton.elim v ((gradedPow (weightRep R 0) (d + 1)).zero 1)]
      exact φ.map_zero 1
    · have hs : Subsingleton ((weightRep R 1).space w) := by
        show Subsingleton (if w = 1 then R else Unit)
        rw [if_neg hw]
        infer_instance
      exact Subsingleton.elim _ _
  · intro R _ d m f hf e he
    simp only [eulerMap, sumFinR_eq]
    apply Finset.sum_eq_zero
    intro r _
    simp only [mulVar]
    split_ifs with h0
    · rfl
    · apply hf r
      have := sum_dec e r h0
      rw [sumFinNat_eq] at he ⊢
      intro h
      apply he
      rw [← this, Nat.cast_add, h, Nat.cast_one]
      ring
  · intro R _ d h1
    refine ⟨fun r => if r = 0 then polyOne d else fun _ => 0, ?_, ?_⟩
    · intro r e he
      by_cases hr : r = 0
      · simp only [hr, if_true, polyOne]
        rw [if_neg]
        intro h; apply he; rw [h]; rfl
      · simp [hr]
    · intro h
      have := congrFun h (fun j => if j = 0 then 1 else 0)
      simp only [eulerMap, sumFinR_eq] at this
      rw [Finset.sum_eq_single 0] at this
      · simp [mulVar, polyOne, sumFinNat_eq] at this
        exact h1 this
      · intro b _ hb
        simp [mulVar, hb]
      · simp
  · intro R _ d h1 ⟨f, hf⟩
    have := congrFun hf (fun _ => 0)
    simp [eulerMap, mulVar, polyOne, sumFinR_eq, sumFinNat_eq] at this
    exact h1 this.symm
  · intro A _ d u r hr
    refine ⟨?_, ?_, ?_⟩
    · intro c
      simp [chartEuler, chartSection, sumFinR_eq, hr]
    · intro j hj
      simp only [chartEuler, cotangentBasis, sumFinR_eq]
      rw [Finset.sum_eq_add j r hj]
      · simp [hj, Ne.symm hj, hr]
      · intro c _ hc
        simp [hc.1, hc.2]
      · simp
      · simp
    · intro a ha k
      simp only [chartEuler, sumFinR_eq] at ha
      rw [sumFinR_eq]
      by_cases hk : k = r
      · subst hk
        have : ∑ j, (if j = k then (0 : A) else a j * cotangentBasis u k j k) =
            -(∑ j, u j * a j) + u k * a k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [↓reduceIte]
          rw [neg_add, ← Finset.sum_neg_distrib]
          have : ∀ j ∈ Finset.univ.erase k,
              (if j = k then (0 : A) else a j * cotangentBasis u k j k) = -(u j * a j) := by
            intro j hj
            have hj' := Finset.ne_of_mem_erase hj
            simp [cotangentBasis, hj', Ne.symm hj']
            ring
          rw [Finset.sum_congr rfl this]
          ring
        rw [this, ha, hr]; ring
      · rw [Finset.sum_eq_single k]
        · simp [hk, cotangentBasis]
        · intro b _ hb
          by_cases hbr : b = r
          · simp [hbr]
          · simp [hbr, cotangentBasis, Ne.symm hb, hk]
        · simp
  · intro A _ d u v r s hrs hr hs huv hv
    refine ⟨?_, ?_⟩
    · intro j hjr hjs
      funext k
      simp only [vecScale, vecSub, cotangentBasis]
      by_cases hkj : k = j
      · subst hkj; simp [hjr, hjs]
      · by_cases hkr : k = r
        · subst hkr; simp [hkj, hrs]
        · by_cases hks : k = s
          · subst hks; simp [hkj, hkr, hv j]; ring
          · simp [hkj, hkr, hks]
    · funext k
      simp only [vecScale, cotangentBasis]
      by_cases hks : k = s
      · subst hks
        simp [Ne.symm hrs]
        linear_combination (-(u k)) * huv
      · by_cases hkr : k = r
        · subst hkr; simp [hks]
        · simp [hks, hkr]
  · intro d hd ⟨a, h1, h2⟩
    simp only [twiceElemSym2, sumFinInt_eq] at h1 h2
    rw [h1] at h2
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : Int)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at cs
    rw [h1] at cs
    have hS : ∑ i, a i * a i = (d : Int) + 1 := by linear_combination (-1 : Int) * h2
    simp only [sq] at cs
    rw [hS] at cs
    have hd' : (2 : Int) ≤ d := by exact_mod_cast hd
    nlinarith
  · exact ⟨fun _ => -2, by simp [sumFinInt]⟩

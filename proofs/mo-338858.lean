import OMAStatements.S_mo_338858
import Mathlib

namespace OMA.P_mo_338858
open OMA.S_mo_338858

theorem foldl_id {α : Type} (f : Int → α → Int) (hf : ∀ acc a, f acc a = acc) :
    ∀ (l : List α) (a : Int), l.foldl f a = a
  | [], _ => rfl
  | x :: l, a => by simp only [List.foldl, hf, foldl_id f hf l]

theorem klR_large (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) : klR u v k = 0 := by
  have h0 : (k == 0) = false := by simp; omega
  have h1 : (k == 1) = false := by simp; omega
  have h2 : (k == 2) = false := by simp; omega
  have h3 : (k == 3) = false := by simp; omega
  unfold klR
  simp only [h0, h1, h2, h3]
  split_ifs <;> (try split) <;> simp_all

theorem rec_small : ∀ k < 5, ∀ u v s : Fin 6,
    (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
        klR u v k =
          if s3Len (s3Mul s u) < s3Len u then
            klR (s3Mul s u) (s3Mul s v) k
          else
            (if k = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k - 1)) +
              ((if k = 0 then 0 else klR u (s3Mul s v) (k - 1)) - klR u (s3Mul s v) k) := by
  decide +kernel

def P1 : Fin 6 → Fin 6 → Nat → Int := fun _ _ k => if k = 0 then 1 else 0

def P0 : Fin 6 → Fin 6 → Nat → Int := fun u v k => if s3Bruhat u v = true ∧ k = 0 then 1 else 0

theorem rhs_P1 : ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v → klDualityRHS u v P1 0 = -1 := by
  decide +kernel

theorem len_dec : ∀ u z v : Fin 6, (s3Bruhat u z && u != z && s3Bruhat z v) = true →
    s3Bruhat u v = true ∧ s3Bruhat z v = true ∧ s3Len v - s3Len z < s3Len v - s3Len u := by
  decide +kernel

theorem len_le3 : ∀ w : Fin 6, s3Len w ≤ 3 := by decide +kernel

theorem dual_small : ∀ k < 5, ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v →
    (if k ≤ s3Len v - s3Len u then P0 u v (s3Len v - s3Len u - k) else 0) - P0 u v k =
      klDualityRHS u v P0 k := by
  decide +kernel

theorem ext_small : ∀ j < 5, ∀ y w : Fin 6,
    parabolicExtDim P0 y w j ≠ 0 → s3Bruhat y w = true ∧ (j + s3Len y) % 2 = s3Len w % 2 := by
  decide +kernel

theorem part2 : ((∀ u v : Fin 6, ∀ i : Fin 3, s3Perm (s3Mul u v) i = s3Perm u (s3Perm v i)) ∧
      (∀ u v : Fin 6, s3Bruhat u v = true → s3Len u ≤ s3Len v) ∧
      (inWI 0 = true ∧ inWI 2 = true ∧ inWI 4 = true ∧ s3Len 0 < s3Len 2 ∧ s3Len 0 < s3Len 4) ∧
      (∀ y : Fin 6, inWI y = true → s3Len (s3Mul 1 y) = s3Len 1 + s3Len y) ∧
      (∀ y w : Fin 6, inWI y = true → inWI w = true →
        s3Bruhat y w = true → s3Bruhat (s3Mul 1 y) (s3Mul 1 w) = true) ∧
      (dotAction (s3Mul 1 0) (-2, 0, 2) = (-1, -1, 2) ∧
        dotAction (s3Mul 1 2) (-2, 0, 2) = (0, -1, 1) ∧
        dotAction (s3Mul 1 4) (-2, 0, 2) = (0, 0, 0))) := by
  decide +kernel

theorem last : ∀ w : Fin 6, inWI w = true → s3Len 0 < s3Len w →
          P0 (s3Mul 1 0) (s3Mul 1 w) 0 = 1 ∧
          ∃ r : Nat, r < 4 ∧ parabolicExtDim P0 0 w r = 1 := by
  decide +kernel

end OMA.P_mo_338858

open OMA.S_mo_338858 OMA.P_mo_338858 in
/-- Everything about S₃ is checked by kernel decision on bounded degrees; large degrees vanish, and P(u,v)(0)=1 follows by induction on length difference from duality at degree 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_338858.main := by
  refine ⟨?_, part2, ?_, ?_, ?_⟩
  · intro W le len extDim hle hext y w hlt j
    by_contra h
    have := hle y w (hext y w j h).1
    omega
  · intro u v s k hs hlen
    rcases lt_or_ge k 5 with hk | hk
    · exact rec_small k hk u v s hs hlen
    · rw [klR_large _ _ _ (by omega), klR_large _ _ _ (by omega), klR_large _ _ _ (by omega),
        klR_large _ _ _ (by omega)]
      simp
      intro _
      exact klR_large _ _ _ (by omega)
  · intro P h1 h2 h3
    have key : ∀ n, ∀ u v, s3Bruhat u v = true → s3Len v - s3Len u < n → P u v 0 = 1 := by
      intro n
      induction n with
      | zero => intro u v _ h; omega
      | succ n ih =>
        intro u v huv hn
        by_cases he : u = v
        · subst he; exact h1 u
        have e := h3 u v 0 huv he
        have hz : P u v (s3Len v - s3Len u) = 0 := h2 u v _ huv he (by omega)
        have hc : klDualityRHS u v P 0 = klDualityRHS u v P1 0 := by
          unfold klDualityRHS
          congr 1
          funext acc z
          split_ifs with hc
          · obtain ⟨_, hzv, hl⟩ := len_dec u z v hc
            have := ih z v hzv (by omega)
            simp [polyMul, P1, this]
          · rfl
        rw [hc, rhs_P1 u v huv he] at e
        simp only [Nat.zero_le, if_true, Nat.sub_zero, hz] at e
        omega
    intro u v huv
    exact key 4 u v huv (by have := len_le3 v; omega)
  · refine ⟨P0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u k
      have : s3Bruhat u u = true := by revert u; decide +kernel
      simp [P0, this]
    · intro u v k h
      simp [P0, h]
    · intro u v k huv hne hk
      have : k ≠ 0 := by
        rintro rfl
        have : ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v → s3Len u < s3Len v := by
          decide +kernel
        have := this u v huv hne
        omega
      simp [P0, this]
    · intro u v k huv hne
      rcases lt_or_ge k 5 with hk | hk
      · exact dual_small k hk u v huv hne
      · have hl := len_le3 v
        have hk' : ¬ k ≤ s3Len v - s3Len u := by omega
        have hk0 : k ≠ 0 := by omega
        rw [if_neg hk']
        unfold klDualityRHS
        rw [foldl_id]
        · simp [P0, hk0]
        · intro acc z
          split_ifs
          · rw [polyMul, foldl_id]
            · simp
            · intro a i
              by_cases hi : k - i = 0
              · rw [klR_large _ _ _ (by omega)]; simp
              · simp [P0, hi]
          · rfl
    · intro y w j h
      rcases lt_or_ge j 5 with hj | hj
      · exact ext_small j hj y w h
      · exfalso
        apply h
        have hl := len_le3 w
        have : ¬ j ≤ s3Len w - s3Len y := by omega
        simp [parabolicExtDim, this]
    · intro w hw hl
      obtain ⟨a, r, -, hr⟩ := last w hw hl
      exact ⟨a, r, hr⟩

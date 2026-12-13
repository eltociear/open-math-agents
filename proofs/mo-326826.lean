import OMAStatements.S_mo_326826
import Mathlib

namespace OMA.P_mo_326826
open OMA.S_mo_326826

lemma sT_invol (b : Bool) (deg : ℕ) {n : ℕ} (v : Fin n → ℚ) :
    signTwist b deg (signTwist b deg v) = v := by
  by_cases h : (b && deg % 2 == 1) = true <;> simp [signTwist, h]

lemma sT_even (b : Bool) (k : ℕ) {n : ℕ} (v : Fin n → ℚ) : signTwist b (2 * k) v = v := by
  simp [signTwist]

lemma sT_false (deg : ℕ) {n : ℕ} (v : Fin n → ℚ) : signTwist false deg v = v := by
  simp [signTwist]

lemma cup_true (p q : ℕ) (x : Fin (torusDim p) → ℚ) (y : Fin (torusDim q) → ℚ) :
    signTwist true (p + q) (torusCup p q x y) =
      torusCup p q (signTwist true p x) (signTwist true q y) := by
  rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q <;>
    first
      | rfl
      | (funext i; simp [signTwist, torusCup])

end OMA.P_mo_326826

open OMA.S_mo_326826 OMA.P_mo_326826 in
/-- Odd degrees: tensor with an odd class of T to land in even degree, use Kunneth injectivity and cancel; the sign twist is an involution acting trivially in even degree. -/
theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro Obj Hom idM prodObj prodHom dim H G kunneth hHid hGid hinj hH hG hEven hT M N f i x
    have key : ∀ {M N : Obj} (f : Hom M N) (n : ℕ) (_ : ∃ k, n = 2 * k)
        (z : Fin (dim N n) → ℚ), G f n z = H f n z := by
      intro M N f n hn z
      obtain ⟨k, rfl⟩ := hn
      exact hEven f k z
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · exact hEven f j x
    · obtain ⟨T, m, hpos⟩ := hT
      have e1 := hG f (idM T) (2 * j + 1) (2 * m + 1) x (fun _ => 1)
      have e2 := hH f (idM T) (2 * j + 1) (2 * m + 1) x (fun _ => 1)
      have e3 := key (prodHom f (idM T)) (2 * j + 1 + (2 * m + 1)) ⟨j + m + 1, by omega⟩
        (kunneth N T (2 * j + 1) (2 * m + 1) (pureTensor x (fun _ => 1)))
      rw [e1, e2, hGid, hHid] at e3
      have e4 := hinj _ _ _ _ _ _ e3
      funext a
      have e5 := congrFun (congrFun e4 a) ⟨0, hpos⟩
      simpa [pureTensor] using e5
  · intro b
    refine ⟨?_, ?_⟩
    · simp [signTwist]
    · intro p q x y
      cases b
      · rw [sT_false, sT_false, sT_false]
      · exact cup_true p q x y
  · intro Obj Hom idM comp dim H ε hid hcomp G
    refine ⟨fun M i x => ?_, fun g f i x => ?_, fun f k x => ?_⟩
    · show signTwist _ i (H (idM M) i (signTwist _ i x)) = x
      rw [hid, sT_invol]
    · show signTwist _ i (H (comp g f) i (signTwist _ i x)) =
        signTwist _ i (H f i (signTwist _ i (signTwist _ i (H g i (signTwist _ i x)))))
      rw [hcomp, sT_invol]
    · show signTwist _ (2 * k) (H f (2 * k) (signTwist _ (2 * k) x)) = H f (2 * k) x
      rw [sT_even, sT_even]
  · intro h
    have := congrFun h ⟨0, by decide⟩
    simp [signTwist, e1Torus] at this
    norm_num at this

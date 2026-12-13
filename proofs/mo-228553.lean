import OMAStatements.S_mo_228553
import Mathlib

namespace OMA.P_mo_228553
open OMA.S_mo_228553

theorem prym_sum {C J : Type} [AddCommGroup J] (alpha : C → J) (sigma : J → J)
    (hs : ∀ x y : J, sigma (x + y) = sigma x + sigma y) {d : Nat} (p : Fin d → C) :
    abelPrymSum alpha sigma p = (∑ i : Fin d, alpha (p i)) - sigma (∑ i : Fin d, alpha (p i)) := by
  show ∑ i : Fin d, (alpha (p i) - sigma (alpha (p i))) = _
  rw [Finset.sum_sub_distrib]
  congr 1
  exact (map_sum (AddMonoidHom.mk' sigma hs) _ _).symm

theorem part2 {R : Type} [CommRing R] {g : Nat} (half : R) (T : (Fin g → R) → (Fin g → R))
    (hh : (2 : R) * half = 1) (hT : IsLinearInvolution T) :
    (∀ u : Fin g → R,
        (∀ i : Fin g, projPlus half T u i + projMinus half T u i = u i) ∧
        T (projPlus half T u) = projPlus half T u ∧
        T (projMinus half T u) = (fun i => -(projMinus half T u i)) ∧
        projPlus half T (projPlus half T u) = projPlus half T u ∧
        projMinus half T (projMinus half T u) = projMinus half T u ∧
        projPlus half T (projMinus half T u) = (fun _ => 0) ∧
        projMinus half T (projPlus half T u) = (fun _ => 0)) ∧
      (∀ v : Fin g → Fin g → R,
        (∀ w : Fin g → R, ∃ c : Fin g → R, linComb c v = w) →
        ∀ w : Fin g → R, T w = (fun i => -(w i)) →
          ∃ c : Fin g → R, linComb c (fun j => projMinus half T (v j)) = w) := by
  obtain ⟨T1, T2, T3⟩ := hT
  have hTP : ∀ u, T (projPlus half T u) = projPlus half T u := by
    intro u
    have h1 : T (fun i => half * (u i + T u i)) = fun i => half * T (fun i => u i + T u i) i :=
      T2 half (fun i => u i + T u i)
    show T (fun i => half * (u i + T u i)) = fun i => half * (u i + T u i)
    rw [h1, T1 u (T u), T3]
    funext i
    show half * (T u i + u i) = half * (u i + T u i)
    ring
  have hTM : ∀ u, T (projMinus half T u) = (fun i => -(projMinus half T u i)) := by
    intro u
    have a1 : T (fun i => (-1 : R) * T u i) = fun i => (-1 : R) * T (T u) i := T2 (-1) (T u)
    have a2 : T (fun i => u i + (-1 : R) * T u i) =
        fun i => T u i + T (fun i => (-1 : R) * T u i) i := T1 u (fun i => (-1 : R) * T u i)
    have a3 : T (fun i => half * (u i + (-1 : R) * T u i)) =
        fun i => half * T (fun i => u i + (-1 : R) * T u i) i :=
      T2 half (fun i => u i + (-1 : R) * T u i)
    have e : projMinus half T u = fun i => half * (u i + (-1 : R) * T u i) := by
      funext i
      show half * (u i - T u i) = _
      ring
    rw [e, a3, a2, a1, T3]
    funext i
    show half * (T u i + -1 * u i) = -(half * (u i + -1 * T u i))
    ring
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨?_, hTP u, hTM u, ?_, ?_, ?_, ?_⟩
    · intro i
      show half * (u i + T u i) + half * (u i - T u i) = u i
      linear_combination (u i) * hh
    · funext i
      show half * (projPlus half T u i + T (projPlus half T u) i) = projPlus half T u i
      rw [hTP u]
      linear_combination (projPlus half T u i) * hh
    · funext i
      show half * (projMinus half T u i - T (projMinus half T u) i) = projMinus half T u i
      rw [hTM u]
      show half * (projMinus half T u i - -(projMinus half T u i)) = projMinus half T u i
      linear_combination (projMinus half T u i) * hh
    · funext i
      show half * (projMinus half T u i + T (projMinus half T u) i) = 0
      rw [hTM u]
      show half * (projMinus half T u i + -(projMinus half T u i)) = 0
      ring
    · funext i
      show half * (projPlus half T u i - T (projPlus half T u) i) = 0
      rw [hTP u]
      ring
  · intro v hv w hw
    obtain ⟨c, hc⟩ := hv w
    refine ⟨c, ?_⟩
    let L : (Fin g → R) →ₗ[R] (Fin g → R) := ⟨⟨T, T1⟩, T2⟩
    have hw' : w = ∑ j : Fin g, c j • v j := by
      funext i
      rw [← hc]
      simp [linComb, Finset.sum_apply]
    have hTw : T w = ∑ j : Fin g, c j • T (v j) := by
      rw [hw']
      show L (∑ j : Fin g, c j • v j) = _
      rw [map_sum]
      simp only [map_smul]
      rfl
    funext i
    show ∑ j : Fin g, c j * (half * (v j i - T (v j) i)) = w i
    have h1 : ∑ j : Fin g, c j * v j i = w i := congrFun hc i
    have h2 : ∑ j : Fin g, c j * T (v j) i = T w i := by
      rw [hTw]
      simp [Finset.sum_apply]
    have h3 : T w i = -(w i) := congrFun hw i
    calc ∑ j : Fin g, c j * (half * (v j i - T (v j) i))
        = half * (∑ j : Fin g, c j * v j i - ∑ j : Fin g, c j * T (v j) i) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = w i := by
          rw [h1, h2, h3]
          linear_combination (w i) * hh

end OMA.P_mo_228553

open OMA.S_mo_228553 OMA.P_mo_228553

/-- All clauses are formal consequences of additivity: the push-pull identities give the Prym
statements, the half-projections are computed from linearity of the involution, Abel–Prym sums
are reindexed by a permutation, and `chi (q x) = N • x` is well defined because `Γ` is `N`-torsion. -/
theorem OMA.solution : type_of% @OMA.S_mo_228553.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J J' _ _ sigma push pull h
    obtain ⟨⟨hs1, hs2⟩, hpush, hpull, hpp, hps, hsp⟩ := h
    have push_sub : ∀ x y : J, push (x - y) = push x - push y :=
      fun x y => map_sub (AddMonoidHom.mk' push hpush) x y
    have sigma_sub : ∀ x y : J, sigma (x - y) = sigma x - sigma y :=
      fun x y => map_sub (AddMonoidHom.mk' sigma hs1) x y
    have pull_zero : pull 0 = 0 := map_zero (AddMonoidHom.mk' pull hpull)
    have key : ∀ z : J, InPrym sigma z → push z = 0 ∧ sigma z = -z := by
      rintro z ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [push_sub, hps, sub_self]
      · rw [sigma_sub, hs2, neg_sub]
    refine ⟨key, ?_, ?_, ?_⟩
    · intro y hy
      have h1 := hpp y
      rw [hy, pull_zero] at h1
      have h2 : sigma y = -y := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h1.symm
      refine ⟨h2, y, ?_⟩
      rw [h2]
      abel
    · rintro z ⟨w, rfl⟩ hz
      have h1 := (key _ hz).2
      rw [hsp] at h1
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    · intro x
      rw [hpp]
      abel
  · intro R _ g half T hh hT
    exact part2 half T hh hT
  · intro C J _ alpha sigma d hs
    refine ⟨?_, ?_, ?_⟩
    · intro π πInv h1 h2 p
      exact Equiv.sum_comp (⟨π, πInv, h1, h2⟩ : Fin d ≃ Fin d)
        (fun i => alpha (p i) - sigma (alpha (p i)))
    · intro p
      exact ⟨_, prym_sum alpha sigma hs.1 p⟩
    · intro hsurj z hz
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨p, hp⟩ := hsurj x
      exact ⟨p, by rw [prym_sum alpha sigma hs.1 p, hp]⟩
  · intro C P Q _ d N q Gamma hsurj hker htor hdiv
    choose s hs using hsurj
    have h1 : ∀ x : P, N • s (q x) = N • x := by
      intro x
      have h := htor _ ((hker (s (q x)) x).1 (hs (q x)))
      rw [smul_sub] at h
      exact sub_eq_zero.mp h
    refine ⟨fun y => N • s y, h1, ?_, ?_, ?_, ?_⟩
    · intro chi' h
      funext y
      have h2 := h (s y)
      rw [hs y] at h2
      exact h2
    · intro x1 x2
      show N • s (q (x1 + x2)) = N • s (q x1) + N • s (q x2)
      rw [h1, h1, h1, smul_add]
    · intro z
      obtain ⟨x, hx⟩ := hdiv z
      exact ⟨q x, (h1 x).trans hx⟩
    · intro psi hsym hpsi
      refine ⟨?_, ?_⟩
      · intro π πInv e1 e2 p
        show N • s (psi (fun i => p (π i))) = N • s (psi p)
        rw [hsym π πInv e1 e2 p]
      · intro z
        obtain ⟨x, hx⟩ := hdiv z
        obtain ⟨p, hp⟩ := hpsi (q x)
        refine ⟨p, ?_⟩
        show N • s (psi p) = z
        rw [hp, h1 x, hx]

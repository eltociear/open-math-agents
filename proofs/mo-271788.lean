import OMAStatements.S_mo_271788
import Mathlib

namespace OMA.P_mo_271788
open OMA.S_mo_271788

theorem sum_add (k : Nat) : ∀ (f g : (Fin k → Bool) → Int),
    sumOverSubsets k (fun I => f I + g I) = sumOverSubsets k f + sumOverSubsets k g := by
  induction k with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    simp only [sumOverSubsets]
    rw [ih (fun I => f (snocBool I false)) (fun I => g (snocBool I false)),
      ih (fun I => f (snocBool I true)) (fun I => g (snocBool I true))]
    ring

theorem sum_mul (k : Nat) (c : Int) : ∀ (f : (Fin k → Bool) → Int),
    sumOverSubsets k (fun I => c * f I) = c * sumOverSubsets k f := by
  induction k with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    simp only [sumOverSubsets]
    rw [ih (fun I => f (snocBool I false)), ih (fun I => f (snocBool I true))]
    ring

theorem decomp (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
    (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)) :
    S.higherSig M f x =
      S.higherSig M (S.proj f) (evenPart x) +
      S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
  unfold HigherSignatureSystem.higherSig
  simp only [sumOverSubsets, evenPart, oddPart, S.basis_even_proj, S.basis_odd_cut]

theorem inv (S : HigherSignatureSystem) (k : Nat) : ∀ (M M' : S.Manifold)
    (h : S.HomotopyEquiv M' M) (f : S.RefMap k M) (x : TorusCohom k),
    S.higherSig M' (S.comp h f) x = S.higherSig M f x := by
  induction k with
  | zero =>
    intro M M' h f x
    unfold HigherSignatureSystem.higherSig
    simp only [sumOverSubsets, S.basis_zero_eq_signature, S.signature_homotopy_invariant h]
  | succ k ih =>
    intro M M' h f x
    rw [decomp, decomp, S.proj_naturality, ih]
    obtain ⟨hN, e⟩ := S.codim1_splitting h f
    rw [e, ih]

end OMA.P_mo_271788

open OMA.S_mo_271788 OMA.P_mo_271788 in
/-- Unfold the subset sum one coordinate at a time; homotopy invariance by induction on k via codimension-1 splitting. -/
theorem OMA.solution : type_of% @OMA.S_mo_271788.main := by
  refine ⟨decomp, fun S k M f x y c => ⟨?_, ?_⟩, inv⟩
  · unfold HigherSignatureSystem.higherSig
    rw [← sum_add]; congr 1; funext I; ring
  · unfold HigherSignatureSystem.higherSig
    rw [← sum_mul]; congr 1; funext I; ring

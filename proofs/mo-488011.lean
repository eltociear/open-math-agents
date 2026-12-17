import OMAStatements.S_mo_488011
import Mathlib

namespace OMA.P_mo_488011
open OMA.S_mo_488011

theorem gen (S : StableCat) (T : ThomSystem S) (r : Int) (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
      S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d)
        (S.shift r (MT F (d + 1))) := by
  have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
  rw [F.pull_neg_gamma, T.Th_triv, T.add_neg_zero, T.Th_zero] at h
  have t1 : S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) := h
  refine ⟨t1, ?_, ?_⟩
  · have := S.rot_right t1
    rwa [S.shift_add, show (1 : Int) + -r = 1 - r by ring] at this
  · have := S.shift_tri r (S.rot_left t1)
    rwa [S.shift_add, S.shift_add, show r + -1 = r - 1 by ring, show r + -r = 0 by ring,
      S.shift_zero] at this

end OMA.P_mo_488011

open OMA.S_mo_488011 OMA.P_mo_488011 in
/-- Feed the negated universal bundle into the sphere-bundle Thom triangle, rewrite Thom spectra via the splitting, then rotate and shift; the r = 1, 2, 4 cases are specializations. -/
theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  refine ⟨fun S T r F d => gen S T r F d, fun S T F d => ?_, fun S T F d => ?_, fun S T F d => ?_⟩
  · obtain ⟨-, h2, h3⟩ := gen S T 1 F d
    rw [show (1 : Int) - 1 = 0 by norm_num, S.shift_zero] at h2 h3
    exact ⟨h2, h3⟩
  · obtain ⟨-, h2, h3⟩ := gen S T 2 F d
    rw [show (1 : Int) - 2 = -1 by norm_num] at h2
    rw [show (2 : Int) - 1 = 1 by norm_num] at h3
    exact ⟨h2, h3⟩
  · obtain ⟨-, h2, h3⟩ := gen S T 4 F d
    rw [show (1 : Int) - 4 = -3 by norm_num] at h2
    rw [show (4 : Int) - 1 = 3 by norm_num] at h3
    exact ⟨h2, h3⟩

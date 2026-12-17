import OMAStatements.S_mo_393719
import Mathlib

namespace OMA.P_mo_393719
open OMA.S_mo_393719

theorem eis_ext {x y : Eisenstein} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

end OMA.P_mo_393719

open OMA.S_mo_393719 OMA.P_mo_393719 in
/-- All matrix identities are checked entrywise by unfolding the explicit definitions and `ring`. -/
theorem OMA.solution : type_of% @OMA.S_mo_393719.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [Eis.omega, Eis.one]
  · simp [Eis.sub, Eis.omega, Eis.omega2, Eis.zero]
  · intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mat3.mul, Mat3.id, Mat3.scalar, Mat3.smul, Mat3.sub, Kmat, KinvMat, Emat, Fmat,
          Eis.mul, Eis.add, Eis.sub, Eis.zero, Eis.one, Eis.omega, Eis.omega2, Eisenstein.mk.injEq] <;>
        (try constructor) <;> ring
  · intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have hE : Mat3.cube (Emat ⟨a1, a2⟩ ⟨b1, b2⟩) =
        Mat3.scalar (Eis.mul (Eis.mul (Eis.mul ⟨a1, a2⟩ ⟨a1, a2⟩) ⟨b1, b2⟩)
          (Eis.add (Eis.mul ⟨a1, a2⟩ ⟨b1, b2⟩) Eis.one)) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mat3.cube, Mat3.mul, Mat3.scalar, Emat,
          Eis.mul, Eis.add, Eis.sub, Eis.zero, Eis.one, Eisenstein.mk.injEq] <;>
        (try constructor) <;> ring
    have hF : Mat3.cube (Fmat ⟨b1, b2⟩) = Mat3.scalar ⟨b1, b2⟩ := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mat3.cube, Mat3.mul, Mat3.scalar, Fmat,
          Eis.mul, Eis.add, Eis.sub, Eis.zero, Eis.one, Eisenstein.mk.injEq] <;>
        (try constructor) <;> ring
    have hK : Mat3.cube Kmat = Mat3.id := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hs : ∀ c : Eisenstein, ∀ M : Mat3, Mat3.mul (Mat3.scalar c) M = Mat3.mul M (Mat3.scalar c) := by
      intro c M
      obtain ⟨c1, c2⟩ := c
      funext i j
      fin_cases i <;> fin_cases j <;> apply eis_ext <;>
        simp [Mat3.mul, Mat3.scalar, Eis.mul, Eis.add, Eis.zero] <;> ring
    refine ⟨hE, hF, hK, fun M => ⟨?_, ?_, ?_⟩⟩
    · rw [hE]; exact hs _ M
    · rw [hF]; exact hs _ M
    · rw [hK]; exact hs _ M
  · intro b h
    have := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    simp [Mat3.mul, Kmat, Fmat, Eis.mul, Eis.add, Eis.zero, Eis.one, Eis.omega, Eis.omega2] at this

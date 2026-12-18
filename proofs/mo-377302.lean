import OMAStatements.S_mo_377302
import Mathlib
namespace OMA.P_mo_377302
open OMA.S_mo_377302

def num (u v w : ℂ) (x : ℂ) : Numerator := ⟨-u, w * (1 - x) + u - v * x, v * x⟩

theorem has (u v w t : ℂ) (h : u + v + w + t = 0) (x : Chart) :
    HasResidues x (num u v w x.val) u v w t := by
  have ht : t = -(u + v + w) := by linear_combination h
  subst ht
  refine ⟨by simp [num], rfl, ?_, ?_⟩ <;> simp only [eval, num] <;> ring

theorem uniq (u v w t : ℂ) (x : Chart) (p : Numerator) (hp : HasResidues x p u v w t) :
    p = num u v w x.val := by
  obtain ⟨h1, h2, h3, -⟩ := hp
  obtain ⟨a, b, c⟩ := p
  simp only [eval] at h1 h2 h3
  simp only [num, Numerator.mk.injEq]
  refine ⟨by linear_combination -h1, by linear_combination h3 + h1 - h2, h2⟩

theorem bij (u v w t : ℂ) (h : u + v + w + t = 0) : Function.Bijective (forget u v w t) := by
  refine ⟨fun y z hyz => ?_, fun x => ⟨⟨(x, num u v w x.val), has u v w t h x⟩, rfl⟩⟩
  obtain ⟨⟨x, p⟩, hp⟩ := y
  obtain ⟨⟨x', q⟩, hq⟩ := z
  simp only [forget] at hyz
  subst hyz
  have e1 := uniq u v w t x p hp
  have e2 := uniq u v w t x q hq
  subst e1; subst e2; rfl
end OMA.P_mo_377302

/-- The residue equations determine the numerator uniquely (linear system), and are solvable iff residues sum to zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  refine ⟨OMA.P_mo_377302.bij, OMA.P_mo_377302.bij _ _ _ _ (by norm_num),
    OMA.P_mo_377302.bij _ _ _ _ (by norm_num), fun x => ⟨_, _,
      OMA.P_mo_377302.has _ _ _ _ (by norm_num) x, OMA.P_mo_377302.has _ _ _ _ (by norm_num) x, ?_⟩⟩
  intro h
  have := congrArg OMA.S_mo_377302.Numerator.a h
  simp [OMA.P_mo_377302.num] at this


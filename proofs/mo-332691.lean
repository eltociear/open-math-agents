import OMAStatements.S_mo_332691
import Mathlib

namespace OMA.P_mo_332691
open scoped unitInterval

instance contrI : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The identity path of the interval. -/
def idI : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

end OMA.P_mo_332691

open scoped unitInterval in
open OMA.S_mo_332691 OMA.P_mo_332691 in
/-- Take a loop p with nontrivial class and f the indicator of the trivial class. Every class
from 0 to 1 in the contractible interval pulls back to [p], so the pullback of f there is 0,
forcing the right side to vanish, while the constant class at 0 pulls back to the trivial class,
where f e-composite = f equals 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x _
  rintro ⟨mX, mI, e, hu, h0, hnat⟩
  obtain ⟨c, hc⟩ := exists_ne (Path.Homotopic.Quotient.refl x)
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  let f : H0 k x x := fun c => if c = Path.Homotopic.Quotient.refl x then 1 else 0
  have hpf : pull p p.source.symm p.target.symm f = 0 := by
    funext q
    have hq : q = Path.Homotopic.Quotient.mk idI := Subsingleton.elim _ _
    subst hq
    have : ((Path.Homotopic.Quotient.mk idI).map p.toContinuousMap).cast
        p.source.symm p.target.symm = Path.Homotopic.Quotient.mk p := by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
    simp only [pull, f, Pi.zero_apply]
    rw [this]; exact if_neg hc
  have := congrFun (hnat p f e) (Path.Homotopic.Quotient.refl 0)
  rw [hu, hpf, h0] at this
  have h1 : ((Path.Homotopic.Quotient.refl (0 : I)).map p.toContinuousMap).cast
      p.source.symm p.source.symm = Path.Homotopic.Quotient.refl x := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_refl]
    congr 1
    ext t
    simp
  simp only [pull, f, Pi.zero_apply] at this
  rw [h1, if_pos rfl] at this
  exact one_ne_zero this

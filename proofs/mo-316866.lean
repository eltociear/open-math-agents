import OMAStatements.S_mo_316866

namespace OMA.P_mo_316866
open OMA.S_mo_316866

def x : Word 1 1 := ⟨![((0 : Fin 2), false), ((1 : Fin 2), true)], by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

def y : Word 1 2 := ⟨![((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), false)], by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

end OMA.P_mo_316866

/-- Counterexample n=1, m=1 (top group): x=(0,f)(1,t), y=x(1,f) appends a_1 at the last position j=2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  have := h 1 one_pos 1 1 OMA.P_mo_316866.x OMA.P_mo_316866.y (Fin.last 2)
    (by unfold OMA.S_mo_316866.InStage OMA.P_mo_316866.x; decide)
    (by unfold OMA.S_mo_316866.InStage OMA.P_mo_316866.x; decide)
    (by unfold OMA.S_mo_316866.Nondegenerate OMA.P_mo_316866.x; decide)
    (by unfold OMA.S_mo_316866.Nondegenerate OMA.P_mo_316866.y; decide)
    (by unfold OMA.S_mo_316866.AppendedAt OMA.P_mo_316866.x OMA.P_mo_316866.y; decide)
  exact lt_irrefl _ this.2

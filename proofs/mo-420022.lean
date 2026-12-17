import OMAStatements.S_mo_420022
import Mathlib
open OMA.S_mo_420022

namespace OMA.P_mo_420022

theorem cohom_dim {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
    Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.zero_apply]
  have e1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  have e2 : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank k (LinearMap.range f) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have e3 := LinearMap.finrank_range_add_finrank_ker g
  unfold Cohom
  omega

end OMA.P_mo_420022

set_option maxHeartbeats 1600000 in
/-- Rank-nullity bookkeeping turns the Noether/signature/Hodge hypotheses into h10 + r1 + r2 ≤ h01 ≤ 1 + h10 - r1 - r2, forcing all ranks to vanish. -/
theorem OMA.solution : type_of% @OMA.S_mo_420022.main := by
  refine ⟨fun f g h => OMA.P_mo_420022.cohom_dim f g h, ?_⟩
  intro k _ E1 _ _ _ d1_00 d1_10 d1_01 d1_11 d1_02 d1_12 d2_01 d2_02 b_pos b_neg c1_sq c2
    hc10 hc11 hc12 hn00 h00 h10 hS h02 h12 hr11 hr22
  dsimp only
  intro hpl hb2 hc2 hN hsig hbp
  have z00 : Module.finrank k (LinearMap.range d1_00) = 0 := by
    rw [h00, LinearMap.range_zero, finrank_bot]
  have z10 : Module.finrank k (LinearMap.range d1_10) = 0 := by
    rw [h10, LinearMap.range_zero, finrank_bot]
  have z02 : Module.finrank k (LinearMap.range d1_02) = 0 := by
    rw [h02, LinearMap.range_zero, finrank_bot]
  have z12 : Module.finrank k (LinearMap.range d1_12) = 0 := by
    rw [h12, LinearMap.range_zero, finrank_bot]
  have F1 := OMA.P_mo_420022.cohom_dim d1_00 d1_10 hc10
  have F2 := LinearMap.finrank_range_add_finrank_ker d2_01
  have F3 := LinearMap.finrank_range_add_finrank_ker d1_01
  have F4 := Submodule.finrank_quotient_add_finrank (LinearMap.range d2_01)
  have F5 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_10)
  have F6 := OMA.P_mo_420022.cohom_dim d1_01 d1_11 hc11
  have F7 := LinearMap.finrank_range_add_finrank_ker d2_02
  have F7' := LinearMap.finrank_range_add_finrank_ker d1_02
  have F8 := Submodule.finrank_quotient_add_finrank (LinearMap.range d2_02)
  have F8' := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_11)
  have F9 := OMA.P_mo_420022.cohom_dim d1_02 d1_12 hc12
  have F10 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_12)
  have F0 := LinearMap.finrank_range_add_finrank_ker d1_00
  have s00 : Module.finrank k (E1 0 0) = Module.finrank k (E1 2 2) := hS 0 0
  have s01 : Module.finrank k (E1 0 1) = Module.finrank k (E1 2 1) := hS 0 1
  have s10 : Module.finrank k (E1 1 0) = Module.finrank k (E1 1 2) := hS 1 0
  have s02 : Module.finrank k (E1 0 2) = Module.finrank k (E1 2 0) := hS 0 2
  have hr1 : Module.finrank k (LinearMap.range d1_01) = 0 := by omega
  have hr2 : Module.finrank k (LinearMap.range d2_01) = 0 := by omega
  have hr3 : Module.finrank k (LinearMap.range d1_11) = 0 := by omega
  have hr4 : Module.finrank k (LinearMap.range d2_02) = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr1)
  · exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  · exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr2)
  · exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  all_goals omega

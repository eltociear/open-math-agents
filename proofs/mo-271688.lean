import OMAStatements.S_mo_271688
import Mathlib

namespace OMA.P_mo_271688

open OMA.S_mo_271688

theorem mod3 : ∀ x y z : ZMod 3,
    2 * x * x - 4 * y * y + y * z + z * y - 4 * z * z = 0 → 4 * x - 3 * y - 3 * z ≠ 1 := by
  decide

theorem v2_irred (e : L3Vec)
    (h : (block 2 1 2).pair e e = 0) : (block 2 1 2).pair polV2 e ≠ 1 := by
  intro h1
  simp only [block, polV2] at h h1
  have h' := congrArg (fun t : ℤ => (t : ZMod 3)) h
  have h1' := congrArg (fun t : ℤ => (t : ZMod 3)) h1
  push_cast at h' h1'
  apply mod3 (e.x : ZMod 3) (e.y : ZMod 3) (e.z : ZMod 3)
  · linear_combination h'
  · linear_combination h1'

end OMA.P_mo_271688

open OMA.S_mo_271688 OMA.P_mo_271688 in
/-- Mark the lattice ⟨2⟩⊕[[-4,1],[1,-4]] on one abelian surface; v₁ and v₂ are irreducible principal
polarizations giving curves C, D with the same Jacobian, and C ≠ D since div(v₁)=2 ≠ 1=div(v₂). -/
theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta hexist hjac hiso
  obtain ⟨m, A, hm⟩ := hexist (block 2 1 2) 2 1 2 (by norm_num) (by norm_num) (fun _ _ => rfl)
    l3Embed l3Retract
    (by intro u v; simp only [l3Embed, addL, addU, U3Vec.mk.injEq]; refine ⟨trivial, trivial, trivial, ?_, trivial, ?_⟩ <;> ring)
    (by intro u v; rfl)
    (by intro u; rfl)
    (by intro u v; simp only [u3Lattice, l3Embed, block]; ring)
  obtain ⟨C, hC, tC⟩ := hjac m A _ hm polV1 (by simp [block, polV1]) (by simp [block, polV1])
    (by
      intro e _ h
      simp only [block, polV1] at h
      omega)
  obtain ⟨D, hD, tD⟩ := hjac m A _ hm polV2 (by simp [block, polV1, polV2]) (by simp [block, polV2])
    (fun e he => v2_irred e he)
  refine ⟨C, D, ?_, by rw [hC, hD], by rw [hC, hD]⟩
  rintro rfl
  obtain ⟨g, hg⟩ := hiso m A _ hm C polV1 polV2 tC tD
  have key := g.map_pair polV1 (g.invFun ⟨1, 1, 0⟩)
  rw [hg, g.right_inv] at key
  simp only [block, polV1, polV2] at key
  omega

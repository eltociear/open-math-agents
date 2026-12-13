import OMAStatements.S_mo_490102
import Mathlib

namespace OMA.P_mo_490102

def gens {r : ℕ} (R : Set (FreeGroup (Fin r))) : Set (FreeGroup (Fin r) × FreeGroup (Fin r)) :=
  Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
    (fun w : FreeGroup (Fin r) => ((1 : FreeGroup (Fin r)), w)) '' R

lemma hdiag {r : ℕ} (R : Set (FreeGroup (Fin r))) (w : FreeGroup (Fin r)) :
    (w, w) ∈ Subgroup.closure (gens R) := by
  refine FreeGroup.induction_on w (one_mem _) (fun i => ?_) (fun i hi => ?_) (fun x y hx hy => ?_)
  · exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  · have h := inv_mem hi
    rwa [Prod.inv_mk] at h
  · have h := mul_mem hx hy
    rwa [Prod.mk_mul_mk] at h

lemma hnormal {r : ℕ} (R : Set (FreeGroup (Fin r))) :
    ((Subgroup.closure (gens R)).comap
      (MonoidHom.inr (FreeGroup (Fin r)) (FreeGroup (Fin r)))).Normal := by
  refine ⟨fun w hw g => ?_⟩
  have hw' : ((1 : FreeGroup (Fin r)), w) ∈ Subgroup.closure (gens R) := hw
  show ((1 : FreeGroup (Fin r)), g * w * g⁻¹) ∈ Subgroup.closure (gens R)
  have h := mul_mem (mul_mem (hdiag R g) hw') (inv_mem (hdiag R g))
  have he : (g, g) * ((1 : FreeGroup (Fin r)), w) * (g, g)⁻¹ =
      ((1 : FreeGroup (Fin r)), g * w * g⁻¹) := by
    ext <;> simp
  rw [← he]
  exact h

end OMA.P_mo_490102

open OMA.S_mo_490102 OMA.P_mo_490102 in
/-- Diagonal pairs lie in the closure by induction on the free group, pairs (1, w) with w in the normal closure lie in it since they form a normal subgroup containing R, and (u, v) = (u, u) * (1, u⁻¹ v). -/
theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R hsurj hker
  show fiberProd θ = Subgroup.closure (gens R)
  apply le_antisymm
  · have hN := hnormal R
    have hR : R ⊆ ((Subgroup.closure (gens R)).comap
        (MonoidHom.inr (FreeGroup (Fin r)) (FreeGroup (Fin r))) : Set (FreeGroup (Fin r))) :=
      fun w hw => Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)
    have hle := Subgroup.normalClosure_le_normal hR
    rintro ⟨u, v⟩ huv
    have huv' : θ u = θ v := huv
    have hk : u⁻¹ * v ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, huv']
      simp
    rw [hker] at hk
    have h1 : ((1 : FreeGroup (Fin r)), u⁻¹ * v) ∈ Subgroup.closure (gens R) := hle hk
    have h2 := mul_mem (hdiag R u) h1
    have he : (u, u) * ((1 : FreeGroup (Fin r)), u⁻¹ * v) = (u, v) := by
      ext <;> simp
    rw [← he]
    exact h2
  · rw [Subgroup.closure_le]
    rintro p (⟨i, rfl⟩ | ⟨w, hw, rfl⟩)
    · show θ _ = θ _
      rfl
    · show θ 1 = θ w
      have hwk : w ∈ θ.ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure hw
      rw [map_one, MonoidHom.mem_ker.1 hwk]

import OMAStatements.S_mo_233145
import Mathlib

namespace OMA.P_mo_233145

open OMA.S_mo_233145
open scoped TensorProduct

abbrev V : Type := Fin 2 → ZMod 2
abbrev G : Type := (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ

def e1 : V := ![1, 0]
def e2 : V := ![0, 1]

def sM : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
def uM : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]

def sG : G := ⟨sM, sM, by decide, by decide⟩
def uG : G := ⟨uM, uM, by decide, by decide⟩

noncomputable def ρ : G →* (V →ₗ[ZMod 2] V) where
  toFun g := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 2))
  map_one' := by
    rw [Units.val_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    rw [Units.val_mul, Matrix.toLin'_mul]
    rfl

theorem hρ (g : G) (v : V) : ρ g v = (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v :=
  Matrix.toLin'_apply _ _

theorem hs1 : ρ sG e1 = e2 := by rw [hρ]; decide
theorem hs2 : ρ sG e2 = e1 := by rw [hρ]; decide
theorem hu12 : ρ uG (e1 + e2) = e2 := by rw [hρ]; decide

theorem hall : ∀ v : V, v ≠ 0 → v = e1 ∨ v = e2 ∨ v = e1 + e2 := by decide

theorem dec (v : V) : v = v 0 • e1 + v 1 • e2 := by
  ext i
  fin_cases i <;> simp [e1, e2]

theorem simpleV : IsSimpleRep (ZMod 2) G V ρ := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  have key : e1 ∈ W ∧ e2 ∈ W := by
    rcases hall v hv0 with rfl | rfl | rfl
    · refine ⟨hv, ?_⟩
      have h1 := hW sG e1 hv
      rwa [hs1] at h1
    · refine ⟨?_, hv⟩
      have h1 := hW sG e2 hv
      rwa [hs2] at h1
    · have h2 : e2 ∈ W := by
        have h1 := hW uG (e1 + e2) hv
        rwa [hu12] at h1
      refine ⟨?_, h2⟩
      have h1 := hW sG e2 h2
      rwa [hs2] at h1
  rw [eq_top_iff]
  intro w _
  rw [dec w]
  exact W.add_mem (W.smul_mem _ key.1) (W.smul_mem _ key.2)

/-- the symmetric tensor `e1 ⊗ e2 + e2 ⊗ e1` -/
noncomputable def t : V ⊗[ZMod 2] V := e1 ⊗ₜ[ZMod 2] e2 + e2 ⊗ₜ[ZMod 2] e1

theorem two_tor (x : V ⊗[ZMod 2] V) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2) x, h2, zero_smul]

theorem symm_expand (a b c d : ZMod 2) :
    (a • e1 + b • e2) ⊗ₜ[ZMod 2] (c • e1 + d • e2) +
      (c • e1 + d • e2) ⊗ₜ[ZMod 2] (a • e1 + b • e2) = (a * d + b * c) • t := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have key : (a • e1 + b • e2) ⊗ₜ[ZMod 2] (c • e1 + d • e2) +
      (c • e1 + d • e2) ⊗ₜ[ZMod 2] (a • e1 + b • e2) = (a * d + b * c) • t +
        (2 : ZMod 2) • ((a * c) • (e1 ⊗ₜ[ZMod 2] e1) + (b * d) • (e2 ⊗ₜ[ZMod 2] e2)) := by
    simp only [t, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
    module
  rw [key, h2, zero_smul, add_zero]

theorem map_t (g : G) : TensorProduct.map (ρ g) (ρ g) t =
    (ρ g e1) ⊗ₜ[ZMod 2] (ρ g e2) + (ρ g e2) ⊗ₜ[ZMod 2] (ρ g e1) := by
  show TensorProduct.map (ρ g) (ρ g) (e1 ⊗ₜ[ZMod 2] e2 + e2 ⊗ₜ[ZMod 2] e1) = _
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]

theorem St : TensorProduct.map (ρ sG) (ρ sG) t = t := by
  rw [map_t, hs1, hs2]
  exact add_comm _ _

theorem invW : IsInvariant (ZMod 2) G (V ⊗[ZMod 2] V) (tensorRep (ZMod 2) G V V ρ ρ)
    (Submodule.span (ZMod 2) {t}) := by
  intro g x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  show TensorProduct.map (ρ g) (ρ g) (r • t) ∈ Submodule.span (ZMod 2) {t}
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod 2, ρ g e1 = a • e1 + b • e2 := ⟨_, _, dec _⟩
  obtain ⟨c, d, hcd⟩ : ∃ c d : ZMod 2, ρ g e2 = c • e1 + d • e2 := ⟨_, _, dec _⟩
  rw [map_t, hab, hcd, symm_expand]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)

noncomputable def B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun v w : V => v 0 * w 1)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem t_ne : t ≠ 0 := by
  intro h
  have h1 : TensorProduct.lift B t = 1 := by
    show TensorProduct.lift B (e1 ⊗ₜ[ZMod 2] e2 + e2 ⊗ₜ[ZMod 2] e1) = 1
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    show e1 0 * e2 1 + e2 0 * e1 1 = (1 : ZMod 2)
    decide
  rw [h, map_zero] at h1
  exact absurd h1 (by decide)

theorem not_ss : ¬ IsSemisimpleRep (ZMod 2) G (V ⊗[ZMod 2] V)
    (tensorRep (ZMod 2) G V V ρ ρ) := by
  intro hss
  obtain ⟨U, hU, hc⟩ := hss (Submodule.span (ZMod 2) {t}) invW
  have hx : e1 ⊗ₜ[ZMod 2] e2 ∈ Submodule.span (ZMod 2) {t} ⊔ U := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hSu : TensorProduct.map (ρ sG) (ρ sG) u ∈ U := hU sG u hu
  have hSx : r • t + TensorProduct.map (ρ sG) (ρ sG) u = e2 ⊗ₜ[ZMod 2] e1 := by
    have h1 := congrArg (TensorProduct.map (ρ sG) (ρ sG)) hwu
    rw [map_add, map_smul, St, TensorProduct.map_tmul, hs1, hs2] at h1
    exact h1
  have ht : t = u + TensorProduct.map (ρ sG) (ρ sG) u := by
    have h2 : r • t + r • t = 0 := two_tor _
    calc t = e1 ⊗ₜ[ZMod 2] e2 + e2 ⊗ₜ[ZMod 2] e1 := rfl
      _ = (r • t + u) + (r • t + TensorProduct.map (ρ sG) (ρ sG) u) := by rw [hwu, hSx]
      _ = (r • t + r • t) + (u + TensorProduct.map (ρ sG) (ρ sG) u) := by abel
      _ = u + TensorProduct.map (ρ sG) (ρ sG) u := by rw [h2, zero_add]
  have htU : t ∈ U := by
    rw [ht]
    exact U.add_mem hu hSu
  have hmem : t ∈ Submodule.span (ZMod 2) {t} ⊓ U :=
    ⟨Submodule.mem_span_singleton_self t, htU⟩
  rw [hc.inf_eq_bot] at hmem
  exact t_ne ((Submodule.mem_bot _).mp hmem)

end OMA.P_mo_233145

/-- over `ZMod 2` the natural module of `GL₂(𝔽₂)` is simple, but the line spanned by `e1 ⊗ e2 + e2 ⊗ e1` in its tensor square has no invariant complement -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  intro h
  exact OMA.P_mo_233145.not_ss
    (h (ZMod 2) OMA.P_mo_233145.G OMA.P_mo_233145.V OMA.P_mo_233145.ρ OMA.P_mo_233145.simpleV)

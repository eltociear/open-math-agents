import OMAStatements.S_mo_289374

namespace OMA.P_mo_289374
open OMA.S_mo_289374

noncomputable def rk {X Y : Type} [TopologicalSpace Y] {m r : ℕ} (C : Chart X Y m r) (x : X) : ℕ :=
  letI := C.field x
  (C.A x).rank

theorem rk_le {X Y : Type} [TopologicalSpace Y] {m r : ℕ} (C : Chart X Y m r) (x : X) :
    rk C x ≤ r := by
  let := C.field x
  exact Matrix.rank_le_width _

theorem rkT {X Y : Type} [TopologicalSpace Y] {m r : ℕ} (C : Chart X Y m r) (x : X) :
    (letI := C.field x; (C.A x).transpose.rank) = rk C x := by
  let := C.field x
  exact Matrix.rank_transpose _

theorem bound {X Y : Type} [TopologicalSpace Y] {m r : ℕ} (C : Chart X Y m r) (y : Y) :
    C.dim y + rk C (C.π y) ≤ C.baseDim (C.π y) + m := by
  have := C.fiberBound y
  rw [rkT] at this
  exact this

theorem stab_eq {X Y : Type} [TopologicalSpace Y] {m r : ℕ} (C : Chart X Y m r) (x : X) :
    stabilizer C x = r - rk C x := rfl

end OMA.P_mo_289374

open OMA.P_mo_289374 in
/-- Generic points have stabilizer 0 by the height and fibre bounds (so the locus is dense); conversely a
positive-stabilizer fibre-generic point specializes from a generic point of full rank, forcing the codimension bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_289374.main := by
  intro X Y _ m r C
  constructor
  · intro hV
    rw [dense_iff_inter_open]
    rintro U hU ⟨y, hy⟩
    obtain ⟨z, hzg, hyz⟩ := C.cover y
    obtain ⟨w, hwU, hwz⟩ := mem_closure_iff.mp hyz U hU hy
    rw [Set.mem_singleton_iff] at hwz
    subst hwz
    refine ⟨w, hwU, ?_⟩
    show OMA.S_mo_289374.stabilizer C (C.π w) = 0
    by_contra hn
    have h1 := hV _ (Nat.pos_of_ne_zero hn) (C.π w) rfl
    have h2 := C.height w hzg
    have h3 := bound C w
    have h4 := C.baseLe (C.π w)
    have h5 := rk_le C (C.π w)
    rw [stab_eq] at h1 hn
    omega
  · intro hD n hn x hx
    obtain ⟨y, hyx, hdim⟩ := C.fiberGeneric x
    rw [rkT] at hdim
    let F : Set Y := ⋃ z ∈ {z ∈ C.generic | y ∉ closure ({z} : Set Y)}, closure {z}
    have hF : IsClosed F :=
      Set.Finite.isClosed_biUnion (C.finite.subset (fun z hz => hz.1)) (fun _ _ => isClosed_closure)
    have hyF : y ∉ F := by
      simp only [F, Set.mem_iUnion, not_exists]
      intro z hz hyz
      exact hz.2 hyz
    obtain ⟨s, hsU, hsS⟩ := hD.inter_open_nonempty Fᶜ hF.isOpen_compl ⟨y, hyF⟩
    obtain ⟨z, hzg, hsz⟩ := C.cover s
    have hyz : y ∈ closure ({z} : Set Y) := by
      by_contra hc
      apply hsU
      simp only [F, Set.mem_iUnion]
      exact ⟨z, ⟨hzg, hc⟩, hsz⟩
    have hrs : rk C (C.π s) ≤ rk C (C.π z) := C.rankMono s z hsz
    have hsS' : r - rk C (C.π s) = 0 := hsS
    have hne : y ≠ z := by
      rintro rfl
      rw [stab_eq, ← hyx] at hx
      omega
    have hdrop := C.drop y z hyz hne
    have h3 := bound C z
    have h4 := C.baseLe (C.π z)
    have h4' := C.baseLe x
    rw [stab_eq] at hx
    subst hyx
    omega

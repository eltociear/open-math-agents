import OMAStatements.S_mo_264208

open OMA.S_mo_264208 in
/-- k * 1 = 0 forces k = 0; every field is joined, via transport of the isotopy to the linear
marking, to the constant field normalize e₁. -/
theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have hk : ∀ (k : ℤ) (g : G k), M.fibre k g = alpha → k = 0 := by
    intro k g h
    have := M.commutator k g 0
    rw [h] at this
    simpa [alpha] using this
  refine ⟨hk, ?_⟩
  have hvel : ∀ g : G 0, M.fibre 0 g = alpha → ∃ l : G 0,
      JoinedIn {h | M.H h = M.H g} l g ∧ ∀ x i, M.velocity 0 l x i = (alpha i : ℝ) := by
    intro g hg
    obtain ⟨l, hj, hv⟩ := M.linearize g
    refine ⟨l, hj, fun x i => ?_⟩
    rw [hv x i, ← M.column g i, hg]
  have hid : M.fibre 0 M.identity = alpha := funext fun i => (M.column _ i).trans (M.idColumn i)
  obtain ⟨l0, hj0, hv0⟩ := hvel _ hid
  have hl0 : M.fibre 0 l0 = alpha := by
    have hm : M.H l0 = M.H M.identity := hj0.source_mem
    funext i
    rw [M.column, hm, M.idColumn]
  refine ⟨fun x => M.normalize (M.velocity 0 l0 x), ⟨0, l0, hl0, rfl⟩, ?_⟩
  rintro y ⟨k, g, hg, rfl⟩
  obtain rfl := hk k g hg
  obtain ⟨l, hj, hv⟩ := hvel g hg
  have heq : (fun x => M.normalize (M.velocity 0 l0 x)) =
      (fun x => M.normalize (M.velocity 0 l x)) := by
    funext x
    congr 1
    funext i
    rw [hv0, hv]
  rw [heq]
  have hmap := hj.map M.transport
  refine hmap.mono ?_
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨0, h, ?_, rfl⟩
  funext i
  have hh' : M.H h = M.H g := hh
  rw [M.column, hh', ← M.column, hg]

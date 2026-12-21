import OMAStatements.S_mo_419638
universe u
/-- A non-small `W` has `#W ≥ univ`, while `#ZFSet ≤ univ` (inject `x ↦ (rank x, x ∈ V_{rank x+1})`,
a sum of `univ` many small sets), so `#V ≤ #W`. -/
theorem OMA.solution : type_of% @OMA.S_mo_419638.main.{u} := by
  intro W V hW
  rw [not_lt]
  have hWu : Cardinal.univ.{u, u+1} ≤ Cardinal.mk W := by
    have := mt Cardinal.small_iff_lift_mk_lt_univ.2 hW
    simpa using not_lt.1 this
  have hZ : Cardinal.mk ZFSet.{u} ≤ Cardinal.univ.{u, u+1} := by
    let f : ZFSet.{u} → Σ o : Ordinal.{u}, (ZFSet.vonNeumann (Order.succ o)) :=
      fun x => ⟨x.rank, x, ZFSet.mem_vonNeumann_succ x⟩
    let g : (Σ o : Ordinal.{u}, (ZFSet.vonNeumann (Order.succ o))) → ZFSet.{u} :=
      fun s => s.2.1
    have hf : Function.Injective f := Function.LeftInverse.injective (g := g) (fun x => rfl)
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_lift_mk_mul_iSup.{u+1, u+1} _).trans ?_
    have h1 : Cardinal.lift.{u+1} (Cardinal.mk Ordinal.{u}) = Cardinal.univ.{u, u+1} := by
      rw [Cardinal.lift_id, Cardinal.mk_ordinal]
    have h2 : (⨆ o : Ordinal.{u}, Cardinal.mk (ZFSet.vonNeumann (Order.succ o))) ≤
        Cardinal.univ.{u, u+1} := by
      refine ciSup_le' fun o => ?_
      have := Cardinal.small_iff_lift_mk_lt_univ.1 (ZFSet.small_coe (ZFSet.vonNeumann (Order.succ o)))
      simpa using this.le
    calc _ ≤ Cardinal.univ.{u, u+1} * Cardinal.univ.{u, u+1} := by
          rw [h1]; exact mul_le_mul' le_rfl h2
      _ = Cardinal.univ.{u, u+1} := Cardinal.mul_eq_self Cardinal.aleph0_lt_univ.le
  calc Cardinal.mk V ≤ Cardinal.mk ZFSet.{u} := Cardinal.mk_set_le V
    _ ≤ Cardinal.univ.{u, u+1} := hZ
    _ ≤ Cardinal.mk W := hWu

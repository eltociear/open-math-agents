import OMAStatements.S_mo_137801
/-- dimH_mono on the two inclusions and dimH_union. -/
theorem OMA.solution : type_of% @OMA.S_mo_137801.main := fun _ _ s t => ⟨le_min (dimH_mono Set.inter_subset_left) (dimH_mono Set.inter_subset_right), dimH_union s t⟩

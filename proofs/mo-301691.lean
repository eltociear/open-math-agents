import OMAStatements.S_mo_301691
/-- `backward ∘ forward = id` by definition; `backward^[n]` shifts by `n`, so past `max s` the projection is zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  refine ⟨fun x => funext fun k => rfl, ?_⟩
  have hit : ∀ (m : ℕ) (y : ℕ → R) (k : ℕ),
      (OMA.S_mo_301691.backward^[m] y) k = y (k + m) := by
    intro m
    induction m with
    | zero => intro y k; rfl
    | succ m ih =>
      intro y k
      rw [Function.iterate_succ_apply, ih]
      simp only [OMA.S_mo_301691.backward]
      congr 1
  refine ⟨s.sup id + 1, Nat.le_add_left _ _, fun n hn x => funext fun k => ?_⟩
  rw [hit]
  simp only [OMA.S_mo_301691.projection, Pi.zero_apply]
  rw [if_neg]
  intro hmem
  have := Finset.le_sup (f := id) hmem
  simp only [id] at this
  omega

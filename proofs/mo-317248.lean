import OMAStatements.S_mo_317248
/-- Direct element chasing: lift fibre elements through the bijections, and any such f is the identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc y
    obtain ⟨⟨l, m⟩, hlm⟩ := y
    obtain ⟨x, hx, hxu⟩ := ha l
    obtain ⟨x', hx', hxu'⟩ := hb m
    have key : u x = v x' := hc _ _ (by
      rw [← hu, ← hv, hx, hx']; exact hlm)
    refine ⟨⟨(x, x'), key⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp [OMA.S_mo_317248.restrict, hx, hx']
    · intro p hp
      have h1 := congrArg (fun q => q.val.1) hp
      have h2 := congrArg (fun q => q.val.2) hp
      simp only [OMA.S_mo_317248.restrict] at h1 h2
      apply Subtype.ext
      exact Prod.ext (hxu _ h1) (hxu' _ h2)
  · intro A B C u v
    refine ⟨?_, ?_⟩
    · intro hvb x
      obtain ⟨y, hy, hyu⟩ := hvb (u x)
      refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      refine Prod.ext hp ?_
      apply hyu
      rw [← p.property]; exact congrArg u hp
    · intro hub y
      obtain ⟨x, hx, hxu⟩ := hub (v y)
      refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      refine Prod.ext ?_ hp
      apply hxu
      rw [p.property]; exact congrArg v hp
  · intro G I mul e hr hl ρ σ
    constructor
    · rintro ⟨f, hfe, hfm, hfi⟩
      have hid : ∀ x, f x = x := by
        intro x
        have := hfm e x
        rw [hl, hfe, hl] at this
        exact this
      funext i
      have := hfi i e
      rw [hr, hid, hid, hr] at this
      exact this
    · rintro rfl
      exact ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

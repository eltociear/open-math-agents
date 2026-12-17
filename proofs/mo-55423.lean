import OMAStatements.S_mo_55423
/-- If every rational point were torsion, the quotient by torsion would be trivial and have rank 0, contradicting rank ≥ 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_55423.main := by
  intro E _ h
  by_contra hc
  push Not at hc
  have hs : Subsingleton (E.toAffine.Point ⧸ AddCommGroup.torsion E.toAffine.Point) := by
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      induction b using QuotientAddGroup.induction_on with
      | H y =>
        rw [QuotientAddGroup.eq]
        exact hc _
  unfold OMA.S_mo_55423.mwRank at h
  rw [rank_subsingleton'] at h
  norm_num at h

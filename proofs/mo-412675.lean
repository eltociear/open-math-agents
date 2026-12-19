import OMAStatements.S_mo_412675

namespace OMA.P_mo_412675
open OMA.S_mo_412675 Set

def ch (a b : ℤ) : Chain := [(a, fun t => t), (b, fun t => t + 2)]

theorem adm (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : admissible (ch a b) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [ch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨ha, contDiff_id.contDiffOn, Topology.IsEmbedding.subtypeVal, fun t _ => ?_⟩
      simp
    · refine ⟨hb, (contDiff_id.add contDiff_const).contDiffOn,
        (Homeomorph.addRight (2 : ℝ)).isEmbedding.comp Topology.IsEmbedding.subtypeVal, fun t _ => ?_⟩
      simp
  · have hd : Disjoint ((fun t : ℝ => t) '' cube) ((fun t : ℝ => t + 2) '' cube) := by
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      simp only [cube, mem_Icc] at ht hs
      linarith [ht.2, hs.1]
    have hi : Disjoint ((fun t : ℝ => t) '' cubeInterior) ((fun t : ℝ => t + 2) '' cubeInterior) :=
      hd.mono (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)
    exact List.pairwise_pair.mpr ⟨hi, Or.inl hd⟩

end OMA.P_mo_412675

/-- Counterexample: the disconnected chains [0,1]+[2,3] with coefficients (1,1) and (1,-1) are admissible with equal images, but integrating ω = 1 gives 2 versus 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) := by
  intro h
  obtain ⟨ε, -, hω⟩ := h (OMA.P_mo_412675.ch 1 1) (OMA.P_mo_412675.ch 1 (-1))
    (OMA.P_mo_412675.adm 1 1 (Or.inl rfl) (Or.inl rfl))
    (OMA.P_mo_412675.adm 1 (-1) (Or.inl rfl) (Or.inr rfl))
    (by ext x; simp [OMA.S_mo_412675.imageSet, OMA.P_mo_412675.ch])
  have := hω (fun _ => 1) contDiff_const
  simp [OMA.S_mo_412675.chainIntegral, OMA.P_mo_412675.ch] at this

import OMAStatements.S_mo_383063
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace OMA.P_mo_383063
open Set Topology OMA.S_mo_383063

lemma iso (c : ℝ) : Isometry (fun x : ℝ => (x, c)) :=
  Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]

lemma dimH_seg (c : ℝ) : dimH ((fun x : ℝ => (x, c)) '' Icc 0 1) = 1 := by
  rw [(iso c).dimH_image, Real.dimH_of_nonempty_interior]
  · simp
  · rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma mem0 : (0 : ℝ) ∈ levels := Set.mem_insert _ _
lemma mem1 : (1 : ℝ) ∈ levels := Set.mem_insert_of_mem _ ⟨0, by norm_num⟩

end OMA.P_mo_383063

open Set Topology OMA.P_mo_383063

/-- Prescribe the same embedding x ↦ (x,0) of [0,1] on every slice; then G is not injective. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383063.main) := by
  intro h
  have hc : (OMA.S_mo_383063.levels).Countable := (Set.countable_range _).insert 0
  have : Countable OMA.S_mo_383063.levels := hc.to_subtype
  have hf : IsEmbedding (fun p : unitInterval × OMA.S_mo_383063.levels => ((p.1 : ℝ), (p.2 : ℝ))) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have hdf : dimH (range (fun p : unitInterval × OMA.S_mo_383063.levels => ((p.1 : ℝ), (p.2 : ℝ)))) = 1 := by
    apply le_antisymm
    · calc _ ≤ dimH (⋃ t : OMA.S_mo_383063.levels, (fun x : ℝ => (x, (t : ℝ))) '' Icc 0 1) := by
            apply dimH_mono
            rintro _ ⟨⟨x, t⟩, rfl⟩
            exact Set.mem_iUnion.2 ⟨t, x, x.2, rfl⟩
        _ ≤ 1 := by
            rw [dimH_iUnion]
            exact iSup_le fun t => (dimH_seg t).le
    · rw [← dimH_seg 0]
      apply dimH_mono
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨0, mem0⟩), rfl⟩
  have hg : IsEmbedding (fun x : unitInterval => ((x : ℝ), (0 : ℝ))) :=
    ((iso 0).comp isometry_subtype_coe).isEmbedding
  have hdg : dimH (range (fun x : unitInterval => ((x : ℝ), (0 : ℝ)))) = 1 := by
    rw [show (fun x : unitInterval => ((x : ℝ), (0 : ℝ))) = (fun x : ℝ => (x, (0 : ℝ))) ∘ Subtype.val
      from rfl, Set.range_comp, Subtype.range_coe]
    exact dimH_seg 0
  obtain ⟨G, hG, hGe⟩ := h unitInterval _ hf hdf (fun _ x => ((x : ℝ), (0 : ℝ))) (fun _ => hg)
    (fun _ => hdg)
  have := @hG.injective ((0 : unitInterval), ⟨0, mem0⟩) ((0 : unitInterval), ⟨1, mem1⟩)
    (by rw [hGe, hGe])
  simp [Prod.ext_iff] at this

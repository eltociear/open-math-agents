import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1
import Mathlib

open EuclideanGeometry

namespace OMA.Erdos102RichPairs

/-- Two distinct points of a line span that line. -/
theorem line_eq {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) {x y : ℝ²} (hne : x ≠ y)
    (hx : x ∈ L) (hy : y ∈ L) : affineSpan ℝ {x, y} = L := by
  have hle : affineSpan ℝ {x, y} ≤ L := affineSpan_pair_le_of_mem_of_mem hx hy
  have hfin : Module.finrank ℝ (affineSpan ℝ {x, y}).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)
  have hL' : Module.finrank ℝ L.direction = 1 := hL
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨x, subset_affineSpan ℝ _ (by simp)⟩ hle
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hfin.trans hL'.symm)

theorem key (P : Finset ℝ²) :
    12 * Erdos102.richLineCount P ≤ P.card * P.card - P.card := by
  classical
  set f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => affineSpan ℝ {p.1, p.2} with hf
  set T : Finset (AffineSubspace ℝ ℝ²) :=
    (P.offDiag.image f).filter (fun L => IsLine L ∧ 3 < Erdos102.pointsOn P L) with hT
  set s : Finset (ℝ² × ℝ²) := P.offDiag.filter (fun p => f p ∈ T) with hs
  have hfib : ∀ L, IsLine L → 3 < Erdos102.pointsOn P L →
      (P.filter (· ∈ L)).offDiag ⊆ P.offDiag.filter (fun p => f p = L) ∧
      12 ≤ (P.filter (· ∈ L)).offDiag.card := by
    intro L hL h3
    constructor
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hp ⊢
      obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, hne⟩ := hp
      exact ⟨⟨h1, h2, hne⟩, line_eq hL hne h1' h2'⟩
    · have h4 : 4 ≤ (P.filter (· ∈ L)).card := by
        unfold Erdos102.pointsOn at h3
        convert Nat.succ_le_of_lt h3 using 2
      rw [Finset.offDiag_card, ← Nat.mul_sub_one]
      calc 12 = 4 * 3 := rfl
        _ ≤ _ := Nat.mul_le_mul h4 (by omega)
  have hset : {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn P L} = ↑T := by
    ext L
    simp only [Set.mem_ofPred_eq, hT, Finset.coe_filter, Finset.mem_image]
    constructor
    · rintro ⟨hL, h3⟩
      obtain ⟨hsub, h12⟩ := hfib L hL h3
      have hpos : 0 < (P.filter (· ∈ L)).offDiag.card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have := hsub hp
      rw [Finset.mem_filter] at this
      exact ⟨⟨p, this.1, this.2⟩, hL, h3⟩
    · rintro ⟨-, h⟩
      exact h
  have hcount : 12 * T.card ≤ s.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := T)
      (fun x hx => (Finset.mem_filter.mp hx).2), mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ ?_
    intro L hLT
    obtain ⟨hL, h3⟩ := (Finset.mem_filter.mp hLT).2
    obtain ⟨hsub, h12⟩ := hfib L hL h3
    refine h12.trans (Finset.card_le_card ?_)
    intro p hp
    have := hsub hp
    rw [Finset.mem_filter] at this ⊢
    exact ⟨Finset.mem_filter.mpr ⟨this.1, by rw [this.2]; exact hLT⟩, this.2⟩
  unfold Erdos102.richLineCount
  rw [hset, Set.ncard_coe_finset, ← Finset.offDiag_card]
  exact hcount.trans (Finset.card_le_card (Finset.filter_subset _ _))

end OMA.Erdos102RichPairs

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1.H2 := by
  intro P _ hpos
  have h := OMA.Erdos102RichPairs.key P
  have : P.card * P.card - P.card < P.card ^ 2 := by
    rw [sq]
    exact Nat.sub_lt (Nat.mul_pos hpos hpos) hpos
  omega

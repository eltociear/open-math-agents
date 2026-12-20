import OMAStatements.S_mo_382443

namespace OMA.P_mo_382443
open MeasureTheory OMA.S_mo_382443
open scoped ENNReal

theorem key (k : ℕ) (scale : ℝ≥0∞) (c : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    thurstonMeasure k scale (ball k c r) = scale * ENNReal.ofReal (2 * r) ^ k *
      ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
  have hsub : ball k c r ⊆ coordinateDomain k := fun x hx => hx.1
  have hmem : ∀ x : Coordinates k, x ∈ ball k c r ↔ x ∈ coordinateDomain k ∧
      ∀ j, x j - c.val j ≤ r ∧ c.val j - x j ≤ r := by
    intro x
    simp only [ball, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg hr.le, Pi.sub_apply,
      Real.norm_eq_abs, abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => ⟨(h2 j).2, by linarith [(h2 j).1]⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => ⟨by linarith [(h2 j).2], (h2 j).1⟩⟩
  unfold thurstonMeasure
  rw [Measure.smul_apply, Measure.restrict_eq_self _ hsub, smul_eq_mul, mul_assoc]
  congr 1
  let lo : Fin k ⊕ Fin k → ℝ := fun j => Sum.elim (fun i => max 0 (c.val (Sum.inl i) - r))
    (fun i => c.val (Sum.inr i) - r) j
  let hi : Fin k ⊕ Fin k → ℝ := fun j => c.val j + r
  let B1 : Set (Coordinates k) := Set.pi Set.univ (fun j => Set.Icc (lo j) (hi j))
  let B2 : Set (Coordinates k) := Set.pi Set.univ (fun j => Sum.elim
    (fun i => Set.Ioc (lo (Sum.inl i)) (hi (Sum.inl i)))
    (fun i => Set.Icc (lo (Sum.inr i)) (hi (Sum.inr i))) j)
  have h1 : ball k c r ⊆ B1 := by
    intro x hx
    rw [hmem] at hx
    obtain ⟨hd, hb⟩ := hx
    intro j _
    rcases j with i | i
    · have := (hd i).1
      have := hb (Sum.inl i)
      simp only [lo, hi, Sum.elim_inl, Set.mem_Icc, max_le_iff]
      exact ⟨⟨(hd i).1, by linarith [this.2]⟩, by linarith [this.1]⟩
    · have := hb (Sum.inr i)
      simp only [lo, hi, Sum.elim_inr, Set.mem_Icc]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h2 : B2 ⊆ ball k c r := by
    intro x hx
    rw [hmem]
    have hx' : ∀ j, x j ∈ _ := fun j => hx j (Set.mem_univ j)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := hx' (Sum.inl i)
      simp only [lo, hi, Sum.elim_inl, Set.mem_Ioc, max_lt_iff] at this
      exact ⟨this.1.1.le, fun h => by linarith [this.1.1]⟩
    · rcases j with i | i
      · have := hx' (Sum.inl i)
        simp only [lo, hi, Sum.elim_inl, Set.mem_Ioc, max_lt_iff] at this
        exact ⟨by linarith [this.2], by linarith [this.1.2]⟩
      · have := hx' (Sum.inr i)
        simp only [lo, hi, Sum.elim_inr, Set.mem_Icc] at this
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hl : ∀ i : Fin k, ENNReal.ofReal (hi (Sum.inl i) - lo (Sum.inl i)) =
      ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
    intro i
    congr 1
    simp only [lo, hi, Sum.elim_inl]
    rcases le_total 0 (c.val (Sum.inl i) - r) with h | h
    · rw [max_eq_right h, min_eq_left (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right (by linarith)]; ring
  have hrr : ∀ i : Fin k, ENNReal.ofReal (hi (Sum.inr i) - lo (Sum.inr i)) =
      ENNReal.ofReal (2 * r) := by
    intro i; congr 1; simp only [lo, hi, Sum.elim_inr]; ring
  have e1 : volume B1 = ENNReal.ofReal (2 * r) ^ k *
      ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
    simp only [B1]
    rw [volume_pi, Measure.pi_pi, Fintype.prod_sum_type]
    simp only [Real.volume_Icc, hl, hrr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have e2 : volume B2 = ENNReal.ofReal (2 * r) ^ k *
      ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
    simp only [B2]
    rw [volume_pi, Measure.pi_pi, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Real.volume_Icc, Real.volume_Ioc, hl, hrr,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  apply le_antisymm
  · rw [← e1]; exact measure_mono h1
  · rw [← e2]; exact measure_mono h2

end OMA.P_mo_382443

/-- The ball is a product box up to a null boundary; compute its volume coordinatewise. -/
theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r hs hs' hr
  refine ⟨OMA.P_mo_382443.key k scale center r hr, ?_⟩
  rw [OMA.P_mo_382443.key k scale center r hr, OMA.P_mo_382443.key k scale _ 1 one_pos]
  have h0 : ∏ i : Fin k, ENNReal.ofReal (1 + min 1 ((OMA.S_mo_382443.zeroCenter k).val
      (Sum.inl i))) = 1 := by
    simp [OMA.S_mo_382443.zeroCenter]
  rw [h0]
  simp only [mul_one]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  ring

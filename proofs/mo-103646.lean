import OMAStatements.S_mo_103646

namespace OMA.P_mo_103646
open Metric Set OMA.S_mo_103646
open scoped RealInnerProductSpace ContDiff

lemma sphere_pc : PathConnectedSpace Direction := by
  have h : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h 0 zero_le_one)

lemma part1 (f : Space → ℝ) (k : ℕ∞ω) :
    CompactSpace (Quotient (types f k)) ∧ PathConnectedSpace (Quotient (types f k)) ∧
      (T1Space (Quotient (types f k)) ↔
        ∀ n : Direction, IsClosed {m | (types f k).r m n}) ∧
      ∀ j ≤ k, ∃ q : Quotient (types f k) → Quotient (types f j),
        Topology.IsQuotientMap q ∧
        ∀ n, q (Quotient.mk (types f k) n) = Quotient.mk (types f j) n := by
  have := sphere_pc
  have hpre : ∀ n : Direction, Quotient.mk (types f k) ⁻¹' {Quotient.mk (types f k) n} =
      {m | (types f k).r m n} := by
    intro n; ext m; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact Quotient.eq
  refine ⟨Quotient.compactSpace, inferInstance, ⟨fun h n => ?_, fun h => ⟨fun x => ?_⟩⟩, ?_⟩
  · rw [← hpre]; exact (isClosed_singleton).preimage continuous_quotient_mk'
  · induction x using Quotient.inductionOn with
    | h n =>
      rw [← isQuotientMap_quotient_mk'.1.isClosed_preimage]; erw [hpre]
      exact h n
  · intro j hj
    have hr : ∀ a b : Direction, (types f k).r a b → (types f j).r a b := by
      rintro a b ⟨h, hs, ht, hp, hc⟩
      exact ⟨h, hs.of_le hj, ht.of_le hj, hp, hc⟩
    refine ⟨Quotient.map' id hr, ?_, fun n => rfl⟩
    refine Topology.IsQuotientMap.of_comp continuous_quotient_mk' ?_ ?_
    · exact continuous_quot_lift _ continuous_quotient_mk'
    · exact isQuotientMap_quotient_mk'

noncomputable def e : Space := EuclideanSpace.single 2 1

noncomputable def f0 : Space → ℝ := ⇑(innerSL ℝ e)

lemma f0_apply (x : Space) : f0 x = ⟪e, x⟫ := rfl

lemma fderiv_f0 (x : Space) (v : Space) : fderiv ℝ f0 x v = ⟪e, v⟫ := by
  rw [f0, ContinuousLinearMap.fderiv]; rfl

lemma e_inner_e : ⟪e, e⟫ = 1 := by simp [e]

lemma regular : RegularLevel f0 := by
  refine ⟨(innerSL ℝ e).contDiff, fun x _ r => ⟨r • e, ?_⟩⟩
  rw [fderiv_f0, inner_smul_right, e_inner_e, mul_one]

def P : Set Space := {x | ⟪e, x⟫ = 0}

lemma contour_zero (n : Direction) (h : ⟪e, n.val⟫ = 0) : contour f0 n = project n '' P := by
  unfold contour; congr 1; ext x; simp [f0_apply, fderiv_f0, h, P]

lemma contour_ne (n : Direction) (h : ⟪e, n.val⟫ ≠ 0) : contour f0 n = ∅ := by
  unfold contour; simp [fderiv_f0, h]

lemma rel (k : ℕ∞ω) (n m : Direction) (hP : ⟪e, n.val⟫ = ⟪e, m.val⟫ ∨ (⟪e, n.val⟫ ≠ 0 ∧ ⟪e, m.val⟫ ≠ 0)) :
    (types f0 k).r n m := by
  set R := (Submodule.span ℝ {n.val - m.val})ᗮ.reflection with hR
  have hnorm : ‖n.val‖ = ‖m.val‖ := by
    rw [mem_sphere_zero_iff_norm.1 n.2, mem_sphere_zero_iff_norm.1 m.2]
  have hRn : R n.val = m.val := Submodule.reflection_sub hnorm
  have hRR : ∀ x, R (R x) = x := fun x => Submodule.reflection_reflection _ x
  have hRm : R m.val = n.val := by rw [← hRn, hRR]
  have himg : ∀ S : Set Space, R.toHomeomorph '' S = {y | R y ∈ S} := by
    intro S; ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [hRR] using hx
    · intro hy; exact ⟨R y, hy, by simp [hRR]⟩
  have hin : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫ := fun x y => R.inner_map_map x y
  have hplane : R.toHomeomorph '' plane n = plane m := by
    rw [himg]; ext y; simp only [plane, mem_ofPred_eq]
    rw [← hRm, hin]
  refine ⟨R.toHomeomorph, R.toContinuousLinearEquiv.contDiff, R.toContinuousLinearEquiv.symm.contDiff,
    hplane, ?_⟩
  by_cases hn : ⟪e, n.val⟫ = 0
  · have hm : ⟪e, m.val⟫ = 0 := by
      rcases hP with h | h
      · rw [← h, hn]
      · exact absurd hn h.1
    rw [contour_zero n hn, contour_zero m hm]
    have hRe : R e = e := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_comm,
        hn, real_inner_comm, hm, sub_zero]
    have hPP : R.toHomeomorph '' P = P := by
      have key : ∀ y, ⟪e, R y⟫ = ⟪e, y⟫ := fun y => by simpa [hRe] using hin e y
      rw [himg]; ext y; simp only [P, mem_ofPred_eq, key]
    have hcomm : R.toHomeomorph '' (project n '' P) = project m '' (R.toHomeomorph '' P) := by
      rw [image_image, image_image]
      apply image_congr
      intro x _
      simp only [project, LinearIsometryEquiv.coe_toHomeomorph]
      rw [map_sub, map_smul, hRn, ← hin n.val x, hRn]
    rw [hcomm, hPP]
  · have hm : ⟪e, m.val⟫ ≠ 0 := by
      rcases hP with h | h
      · rwa [← h]
      · exact h.2
    rw [contour_ne n hn, contour_ne m hm, image_empty]

noncomputable def n0 : Direction := ⟨e, by simp [e]⟩
noncomputable def n1 : Direction := ⟨EuclideanSpace.single 0 1, by simp⟩

lemma n0_ne : ⟪e, n0.val⟫ ≠ 0 := by rw [show n0.val = e from rfl, e_inner_e]; norm_num
lemma n1_eq : ⟪e, n1.val⟫ = 0 := by
  rw [show n1.val = EuclideanSpace.single 0 1 from rfl, e, EuclideanSpace.inner_single_left]
  simp

lemma not_rel (k : ℕ∞ω) (n m : Direction) (hn : ⟪e, n.val⟫ = 0) (hm : ⟪e, m.val⟫ ≠ 0) :
    ¬ (types f0 k).r n m := by
  rintro ⟨h, -, -, -, hc⟩
  rw [contour_zero n hn, contour_ne m hm] at hc
  have : (0 : Space) ∈ project n '' P := ⟨0, by simp [P], by simp [project]⟩
  have h2 : h 0 ∈ h '' (project n '' P) := mem_image_of_mem _ this
  rw [hc] at h2; exact h2

lemma mk_eq_a (k : ℕ∞ω) (n : Direction) :
    Quotient.mk (types f0 k) n = Quotient.mk (types f0 k) n0 ↔ ⟪e, n.val⟫ ≠ 0 := by
  rw [Quotient.eq]
  constructor
  · intro h hn; exact not_rel k n n0 hn n0_ne h
  · intro h; exact rel k n n0 (Or.inr ⟨h, n0_ne⟩)

end OMA.P_mo_103646

open Metric Set OMA.S_mo_103646 OMA.P_mo_103646 RealInnerProductSpace in
/-- General facts are quotient-of-compact/path-connected statements; for the linear height function the two direction types are horizontal (a line contour) and non-horizontal (empty contour), related by Householder reflections. -/
theorem OMA.solution : type_of% @OMA.S_mo_103646.main := by
  refine ⟨fun f _ k => part1 f k, f0, regular, fun k => ?_⟩
  set a := Quotient.mk (types f0 k) n0
  set b := Quotient.mk (types f0 k) n1
  have hab : a ≠ b := by
    intro h; exact not_rel k n1 n0 n1_eq n0_ne (Quotient.eq.1 h.symm)
  have hall : ∀ c, c = a ∨ c = b := by
    intro c
    induction c using Quotient.inductionOn with
    | h n =>
      by_cases hn : ⟪e, n.val⟫ = 0
      · right; exact Quotient.sound (rel k n n1 (Or.inl (by rw [hn, n1_eq])))
      · left; exact (mk_eq_a k n).2 hn
  have hpre : Quotient.mk (types f0 k) ⁻¹' {a} = {n | ⟪e, n.val⟫ ≠ 0} := by
    ext n; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]; exact mk_eq_a k n
  have hopen : IsOpen ({a} : Set (Quotient (types f0 k))) := by
    rw [← isQuotientMap_quotient_mk'.1.isOpen_preimage]
    erw [hpre]
    exact isOpen_ne_fun (continuous_const.inner continuous_subtype_val) continuous_const
  refine ⟨a, b, hab, hall, hopen, ?_, ?_⟩
  · intro hb
    have := (part1 f0 k).2.1
    have hcl : IsClosed ({b} : Set (Quotient (types f0 k))) := by
      have : ({b} : Set (Quotient (types f0 k))) = {a}ᶜ := by
        ext c; simp only [mem_singleton_iff, mem_compl_iff]
        rcases hall c with rfl | rfl
        · simp [hab]
        · simp [Ne.symm hab]
      rw [this]; exact hopen.isClosed_compl
    rcases isClopen_iff.1 ⟨hcl, hb⟩ with h | h
    · exact (h ▸ mem_singleton b : b ∈ (∅ : Set _))
    · have : a ∈ ({b} : Set _) := h ▸ mem_univ a
      exact hab this
  · intro n
    rw [mk_eq_a]
    constructor
    · exact contour_ne n
    · intro h hn
      rw [contour_zero n hn] at h
      exact (image_eq_empty.1 h ▸ (show (0 : Space) ∈ P by simp [P]) : (0 : Space) ∈ (∅ : Set Space))

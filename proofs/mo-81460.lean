import OMAStatements.S_mo_81460
import Mathlib.RingTheory.Valuation.LocalSubring

namespace OMA.P_mo_81460
open TopologicalSpace OMA.S_mo_81460

variable {K : Type} [Field K]

lemma fin_closure (R : Subring K) (T : Set K) (a : K)
    (ha : a ∈ Subring.closure ((R : Set K) ∪ Inv.inv '' T)) :
    ∃ F : Finset K, (F : Set K) ⊆ T ∧
      a ∈ Subring.closure ((R : Set K) ∪ Inv.inv '' (F : Set K)) := by
  classical
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ⟨∅, by simp, Subring.subset_closure (Or.inl hx)⟩
    · exact ⟨{y}, by simpa using hy, Subring.subset_closure (Or.inr ⟨y, by simp, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨G, hG, hyG⟩ := hy
    refine ⟨F ∪ G, by simp [hF, hG], add_mem ?_ ?_⟩
    · exact Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp))) hxF
    · exact Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp))) hyG
  | neg x _ hx =>
    obtain ⟨F, hF, hxF⟩ := hx
    exact ⟨F, hF, neg_mem hxF⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨G, hG, hyG⟩ := hy
    refine ⟨F ∪ G, by simp [hF, hG], mul_mem ?_ ?_⟩
    · exact Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp))) hxF
    · exact Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp))) hyG

lemma key (R : Subring K) (T : Set K)
    (h : ∀ V : ValuationSubring K, R ≤ V.toSubring → ∃ y ∈ T, y ∈ V) :
    ∃ F : Finset K, (F : Set K) ⊆ T ∧
      ∀ V : ValuationSubring K, R ≤ V.toSubring → ∃ y ∈ F, y ∈ V := by
  classical
  by_cases h0 : (0 : K) ∈ T
  · exact ⟨{0}, by simpa using h0, fun V _ => ⟨0, by simp, zero_mem V⟩⟩
  let A : Subring K := Subring.closure ((R : Set K) ∪ Inv.inv '' T)
  have hRA : R ≤ A := fun x hx => Subring.subset_closure (Or.inl hx)
  let G : Set A := {g | ∃ y ∈ T, (g : K) = y⁻¹}
  by_cases hI : Ideal.span G = ⊤
  · have h1 : (1 : A) ∈ Submodule.span A G := by
      have h1' : (1 : A) ∈ Ideal.span G := by rw [hI]; trivial
      exact h1'
    rw [Submodule.mem_span_set'] at h1
    obtain ⟨n, f, g, hsum⟩ := h1
    have hf : ∀ i, ∃ F : Finset K, (F : Set K) ⊆ T ∧
        (f i : K) ∈ Subring.closure ((R : Set K) ∪ Inv.inv '' (F : Set K)) :=
      fun i => fin_closure R T _ (f i).2
    choose Ff hFf hfF using hf
    have hg : ∀ i, ∃ y ∈ T, ((g i : A) : K) = y⁻¹ := fun i => (g i).2
    choose y hyT hy using hg
    refine ⟨Finset.univ.biUnion Ff ∪ Finset.univ.image y, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz | hz
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hz
        exact hFf i hi
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        exact hyT i
    · intro V hRV
      by_contra hcon
      have hnot : ∀ z ∈ (Finset.univ.biUnion Ff ∪ Finset.univ.image y), z ∉ V :=
        fun z hz hzV => hcon ⟨z, hz, hzV⟩
      have hfV : ∀ i, V.valuation (f i : K) ≤ 1 := by
        intro i
        rw [ValuationSubring.valuation_le_one_iff]
        have hle : Subring.closure ((R : Set K) ∪ Inv.inv '' (Ff i : Set K)) ≤ V.toSubring := by
          rw [Subring.closure_le]
          rintro x (hx | ⟨z, hz, rfl⟩)
          · exact hRV hx
          · have hzV : z ∉ V := hnot z (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))
            exact (V.mem_or_inv_mem z).resolve_left hzV
        exact hle (hfF i)
      have hgV : ∀ i, V.valuation ((g i : A) : K) < 1 := by
        intro i
        rw [hy i, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
        exact Or.inr (hnot _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have hsumK : (∑ i, (f i : K) * ((g i : A) : K)) = 1 := by
        have := congrArg (fun a : A => (a : K)) hsum
        simpa using this
      have hlt : V.valuation (∑ i, (f i : K) * ((g i : A) : K)) < 1 := by
        apply Valuation.map_sum_lt _ one_ne_zero
        intro i _
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul' (hfV i) le_rfl) (by rw [one_mul]; exact hgV i)
      rw [hsumK, map_one] at hlt
      exact lt_irrefl _ hlt
  · exfalso
    obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span G) hI
    obtain ⟨y, hyT, hyB⟩ := h B (hRA.trans hAB)
    have hyinv : y⁻¹ ∈ A := Subring.subset_closure (Or.inr ⟨y, hyT, rfl⟩)
    have hmem : y⁻¹ ∈ B.nonunits :=
      hB ⟨⟨y⁻¹, hyinv⟩, Ideal.subset_span ⟨y, hyT, rfl⟩, rfl⟩
    rw [ValuationSubring.inv_mem_nonunits_iff] at hmem
    rcases hmem with rfl | h'
    · exact h0 hyT
    · exact h' hyB

lemma compact_ge (R : Subring K) :
    @IsCompact _ (zariskiRiemannTopology K) {V : ValuationSubring K | R ≤ V.toSubring} := by
  let _ : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
  refine isCompact_generateFrom rfl ?_
  intro P hP hcov
  have hk : ∀ V : ValuationSubring K, R ≤ V.toSubring →
      ∃ y ∈ {y : K | {V : ValuationSubring K | y ∈ V} ∈ P}, y ∈ V := by
    intro V hV
    obtain ⟨p, hpP, hVp⟩ := hcov hV
    obtain ⟨x, rfl⟩ := hP hpP
    exact ⟨x, hpP, hVp⟩
  obtain ⟨F, hFT, hF⟩ := key R _ hk
  refine ⟨(fun y => {V : ValuationSubring K | y ∈ V}) '' (F : Set K), ?_,
    F.finite_toSet.image _, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hFT hy
  · intro V hV
    obtain ⟨y, hy, hyV⟩ := hF V hV
    exact ⟨_, ⟨y, hy, rfl⟩, hyV⟩

lemma up {V₁ V₂ : ValuationSubring K} (h : V₂ ≤ V₁) (o : Set (ValuationSubring K))
    (ho : GenerateOpen {s : Set (ValuationSubring K) | ∃ x : K, s = {V | x ∈ V}} o) :
    V₂ ∈ o → V₁ ∈ o := by
  induction ho with
  | basic s hs =>
    obtain ⟨x, rfl⟩ := hs
    exact fun hx => h hx
  | univ => exact fun _ => trivial
  | inter s t _ _ ihs iht => exact fun hx => ⟨ihs hx.1, iht hx.2⟩
  | sUnion S _ ih =>
    rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, ih s hs hx⟩

lemma closure_iff (V₁ V₂ : ValuationSubring K) :
    V₂ ∈ @closure _ (zariskiRiemannTopology K) {V₁} ↔ V₂ ≤ V₁ := by
  let _ : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
  rw [mem_closure_iff]
  constructor
  · intro h x hx
    obtain ⟨V, hV, hV1⟩ := h {V | x ∈ V} (isOpen_generateFrom_of_mem ⟨x, rfl⟩) hx
    rw [Set.mem_singleton_iff] at hV1
    subst hV1
    exact hV
  · intro h o ho hV2
    exact ⟨V₁, up h o ho hV2, rfl⟩

lemma not_t2 (hex : ∃ V : ValuationSubring K, V ≠ ⊤) :
    ¬ @T2Space (ValuationSubring K) (zariskiRiemannTopology K) := by
  obtain ⟨V, hV⟩ := hex
  intro hT2
  let _ : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
  have : T2Space (ValuationSubring K) := hT2
  have hmem : V ∈ closure {(⊤ : ValuationSubring K)} := (closure_iff ⊤ V).mpr le_top
  rw [closure_singleton] at hmem
  exact hV hmem

end OMA.P_mo_81460

open OMA.P_mo_81460 OMA.S_mo_81460 in
/-- Specialization is inclusion by induction on generated opens; compactness is Alexander's subbasis theorem plus the existence of a valuation ring dominating a proper ideal of R[1/y : y ∈ T]. -/
theorem OMA.solution : type_of% @OMA.S_mo_81460.main := by
  refine ⟨fun K _ => ⟨closure_iff, ?_, ?_, not_t2, ?_, ?_⟩, ?_⟩
  · let _ : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
    refine ⟨fun x y hxy => ?_⟩
    rw [inseparable_iff_mem_closure] at hxy
    exact le_antisymm ((closure_iff y x).mp hxy.1) ((closure_iff x y).mp hxy.2)
  · ext V
    simp only [Set.mem_univ, iff_true]
    exact (closure_iff ⊤ V).mpr le_top
  · let _ : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
    rw [← isCompact_univ_iff]
    convert compact_ge (⊥ : Subring K) using 1
    ext V
    simp
  · intro x
    convert compact_ge (Subring.closure {x}) using 1
    ext V
    simp [Subring.closure_le]
  · apply not_t2
    have hne : Ideal.span {(2 : (⊥ : Subring ℚ))} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro hu
      obtain ⟨⟨a, ha⟩, hmul⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
      have h : (2 : ℚ) * (n : ℚ) = 1 := congrArg Subtype.val hmul
      have h' : (2 : ℤ) * n = 1 := by exact_mod_cast h
      omega
    obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
    refine ⟨B, fun hB' => ?_⟩
    have h2 : (2 : ℚ) ∈ B.nonunits := hB ⟨2, Ideal.subset_span rfl, rfl⟩
    have h3 : (2 : ℚ)⁻¹ ∈ B := by rw [hB']; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_nonunits_iff_or] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · exact h2 h3

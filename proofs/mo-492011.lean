import OMAStatements.S_mo_492011
import Mathlib

open Filter Topology

namespace OMA.P_mo_492011

/-- An uncountable product of copies of the discrete group `ℤ`. -/
abbrev M : Type := ℝ → ℤ

/-- The trivial square-zero extension of `ℤ` by `M`. -/
abbrev R : Type := TrivSqZeroExt ℤ M

/-- Points all of whose coordinates equal `n`, except at most `n` of them. -/
def A (n : ℕ) : Set M := {x | {i | x i ≠ (n : ℤ)}.encard ≤ (n : ℕ∞)}

/-- The union of the sets `A (n + 1)`. -/
def S : Set M := ⋃ n : ℕ, A (n + 1)

lemma isClosed_A (n : ℕ) : IsClosed (A n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : ((n + 1 : ℕ) : ℕ∞) ≤ {i | x i ≠ (n : ℤ)}.encard := by
    have h1 : ¬ ({i | x i ≠ (n : ℤ)}.encard ≤ (n : ℕ∞)) := hx
    rw [not_le] at h1
    push_cast
    exact Order.add_one_le_of_lt h1
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hx'
  have htf : t.Finite := Set.finite_of_encard_eq_coe htc
  have hopen : IsOpen (Set.pi t (fun i => ({x i} : Set ℤ))) :=
    isOpen_set_pi htf (fun i _ => isOpen_discrete _)
  refine mem_of_superset (hopen.mem_nhds (fun i _ => rfl)) ?_
  intro y hy hyA
  have hsub : t ⊆ {i | y i ≠ (n : ℤ)} := fun i hi => by
    have h1 : y i = x i := hy i hi
    show y i ≠ n
    rw [h1]
    exact hts hi
  have h2 := Set.encard_le_encard hsub
  rw [htc] at h2
  have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := h2.trans hyA
  have h4 : n + 1 ≤ n := by exact_mod_cast h3
  omega

lemma zero_notMem (n : ℕ) : (0 : M) ∉ A (n + 1) := by
  intro h
  have h1 : {i : ℝ | (0 : M) i ≠ ((n + 1 : ℕ) : ℤ)} = Set.univ :=
    Set.eq_univ_of_forall fun i => by
      show (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ)
      exact_mod_cast (Nat.succ_ne_zero n).symm
  have h2 : (Set.univ : Set ℝ).encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
    rw [← h1]
    exact h
  rw [Set.infinite_univ.encard_eq] at h2
  simp at h2

lemma not_closed : ¬ IsClosed S := by
  intro hc
  have h0 : (0 : M) ∈ Sᶜ := by
    intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    exact zero_notMem n hn
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.1 hc.isOpen_compl 0 h0
  have hy : (fun i => if i ∈ F then 0 else ((F.card + 1 : ℕ) : ℤ) : M) ∈ Sᶜ := by
    apply hsub
    intro i hi
    have hi' : i ∈ F := hi
    simp only [hi', if_true]
    exact (hu i hi').2
  apply hy
  refine Set.mem_iUnion.2 ⟨F.card, ?_⟩
  show {i | (if i ∈ F then (0 : ℤ) else ((F.card + 1 : ℕ) : ℤ)) ≠ ((F.card + 1 : ℕ) : ℤ)}.encard ≤
    ((F.card + 1 : ℕ) : ℕ∞)
  have hs : {i | (if i ∈ F then (0 : ℤ) else ((F.card + 1 : ℕ) : ℤ)) ≠ ((F.card + 1 : ℕ) : ℤ)} ⊆
      (F : Set ℝ) := by
    intro i hi
    by_contra hF
    have hF' : i ∉ F := hF
    exact hi (by simp only [hF', if_false])
  calc _ ≤ (F : Set ℝ).encard := Set.encard_le_encard hs
    _ = (F.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ _ := by exact_mod_cast Nat.le_succ _

lemma inter_compact (K : Set M) (hK : IsCompact K) : IsClosed (S ∩ K) := by
  have hb : ∀ i : ℝ, ∃ b : ℕ, ∀ x ∈ K, (x i).natAbs ≤ b := by
    intro i
    have hf : ((fun x : M => x i) '' K).Finite :=
      (hK.image (continuous_apply i)).finite_of_discrete
    obtain ⟨b, hb⟩ := (hf.image Int.natAbs).bddAbove
    exact ⟨b, fun x hx => hb ⟨x i, ⟨x, hx, rfl⟩, rfl⟩⟩
  choose b hb using hb
  have hN : ∃ N, {i | b i ≤ N}.Infinite := by
    by_contra h
    have h' : ∀ N, {i | b i ≤ N}.Finite := fun N => by
      by_contra hN
      exact h ⟨N, hN⟩
    have hcount : (Set.univ : Set ℝ).Countable := by
      have e : (Set.univ : Set ℝ) = ⋃ N, {i | b i ≤ N} := by
        symm
        exact Set.eq_univ_of_forall fun i => Set.mem_iUnion.2 ⟨b i, show b i ≤ b i from le_rfl⟩
      rw [e]
      exact Set.countable_iUnion fun N => (h' N).countable
    exact Set.not_countable_univ hcount
  obtain ⟨N, hN⟩ := hN
  have key : S ∩ K = (⋃ n ∈ Finset.range N, A (n + 1)) ∩ K := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      refine ⟨?_, hxK⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion₂.2 ⟨n, ?_, hn⟩
      rw [Finset.mem_range]
      by_contra hlt
      have hfin : {i | x i ≠ ((n + 1 : ℕ) : ℤ)}.Finite := Set.finite_of_encard_le_coe hn
      obtain ⟨i, hi, hi2⟩ := (hN.sdiff hfin).nonempty
      have hxi : x i = ((n + 1 : ℕ) : ℤ) := by
        by_contra h'
        exact hi2 h'
      have h1 := hb i x hxK
      have h2 : b i ≤ N := hi
      rw [hxi, Int.natAbs_natCast] at h1
      omega
    · rintro ⟨hx, hxK⟩
      refine ⟨?_, hxK⟩
      obtain ⟨n, -, hn⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  rw [key]
  exact (isClosed_biUnion_finset fun n _ => isClosed_A _).inter hK.isClosed

lemma not_cg : ¬ CompactlyGeneratedSpace R := by
  intro h
  have hcl : IsClosed ((TrivSqZeroExt.snd : R → M) ⁻¹' S) := by
    refine CompactlyGeneratedSpace.isClosed (fun K hK => ?_)
    have h1 : IsClosed (S ∩ (TrivSqZeroExt.snd : R → M) '' K) :=
      inter_compact _ (hK.image TrivSqZeroExt.continuous_snd)
    have e : (TrivSqZeroExt.snd : R → M) ⁻¹' S ∩ K =
        (TrivSqZeroExt.snd : R → M) ⁻¹' (S ∩ (TrivSqZeroExt.snd : R → M) '' K) ∩ K := by
      ext r
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨a, ⟨r, b, rfl⟩⟩, b⟩
      · rintro ⟨⟨a, _⟩, b⟩
        exact ⟨a, b⟩
    rw [e]
    exact (h1.preimage TrivSqZeroExt.continuous_snd).inter hK.isClosed
  have h2 := hcl.preimage (TrivSqZeroExt.continuous_inr (R := ℤ) (M := M))
  exact not_closed h2

/-- The open ideal of elements with zero scalar part whose module part vanishes on `F`. -/
def idealJ (F : Finset ℝ) : Ideal R where
  carrier := {r | r.fst = 0 ∧ ∀ i ∈ F, r.snd i = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], fun i hi => by simp [ha' i hi, hb' i hi]⟩
  zero_mem' := ⟨by simp, fun i _ => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨by simp [ha], fun i hi => by simp [ha, ha' i hi]⟩

lemma mem_J (F : Finset ℝ) (r : R) : r ∈ idealJ F ↔ r.fst = 0 ∧ ∀ i ∈ F, r.snd i = 0 := Iff.rfl

lemma isOpen_J (F : Finset ℝ) : IsOpen ((idealJ F : Ideal R) : Set R) := by
  have e : ((idealJ F : Ideal R) : Set R) = (TrivSqZeroExt.fst : R → ℤ) ⁻¹' {0} ∩
      ⋂ i ∈ F, (fun r : R => r.snd i) ⁻¹' {0} := by
    ext r
    simp only [SetLike.mem_coe, mem_J, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter]
  rw [e]
  exact ((isOpen_discrete _).preimage TrivSqZeroExt.continuous_fst).inter
    (isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage
      ((continuous_apply i).comp TrivSqZeroExt.continuous_snd))

lemma admissible : OMA.S_mo_492011.Admissible R := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro U hU
    have hU' : U ∈ (𝓝 (0 : ℤ) ×ˢ 𝓝 (0 : M) : Filter (ℤ × M)) := by
      rw [TrivSqZeroExt.nhds_def] at hU
      exact hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.1 hU'
    rw [nhds_pi, Filter.mem_pi'] at hW
    obtain ⟨F, t, ht, htW⟩ := hW
    refine ⟨idealJ F, isOpen_J F, ?_⟩
    intro r hr
    have hr' := (mem_J F r).1 hr
    have h1 : TrivSqZeroExt.fst r ∈ V := by
      rw [hr'.1]
      exact mem_of_mem_nhds hV
    have h2 : TrivSqZeroExt.snd r ∈ W := by
      refine htW fun i hi => ?_
      show TrivSqZeroExt.snd r i ∈ t i
      rw [hr'.2 i hi]
      exact mem_of_mem_nhds (ht i)
    exact hVW (show ((TrivSqZeroExt.fst r, TrivSqZeroExt.snd r) : ℤ × M) ∈ V ×ˢ W from ⟨h1, h2⟩)
  · refine ⟨idealJ ∅, isOpen_J ∅, fun U hU => ⟨2, ?_⟩⟩
    have hbot : idealJ ∅ ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      have ha' := ((mem_J ∅ a).1 ha).1
      have hb' := ((mem_J ∅ b).1 hb).1
      rw [Ideal.mem_bot]
      exact TrivSqZeroExt.ext (by simp [ha', hb']) (by simp [ha', hb'])
    rw [hbot]
    intro r hr
    have hr0 : r = 0 := by simpa using hr
    rw [hr0]
    exact mem_of_mem_nhds hU

end OMA.P_mo_492011

/-- Counterexample: the trivial square-zero extension of `ℤ` by the uncountable product `ℝ → ℤ` of
discrete groups is admissible, but the union of the closed sets "all but at most `n` coordinates
equal `n`" meets every compact set in a closed set without being closed. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492011.main) := fun h =>
  OMA.P_mo_492011.not_cg (h OMA.P_mo_492011.R OMA.P_mo_492011.admissible)

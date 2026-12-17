import OMAStatements.S_mo_470913
import Mathlib

namespace OMA.P_mo_470913
open OMA.S_mo_470913

theorem faces_supp {A B : Type*} (D : (A →₀ ℤ) →+ (B →₀ ℤ)) (l : A →₀ ℤ) (b : B)
    (h : D l b ≠ 0) : ∃ a, l a ≠ 0 ∧ D (Finsupp.single a 1) b ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have e : D l = ∑ a ∈ l.support, l a • D (Finsupp.single a 1) := by
    conv_lhs => rw [← Finsupp.sum_single l]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finsupp.smul_apply, hc a (Finsupp.mem_support_iff.mp ha), smul_zero]

theorem inside_D {X : Type*} {A B : Type _} [TopologicalSpace X] (U : A → Set X) (V : B → Set X)
    (D : (A →₀ ℤ) →+ (B →₀ ℤ)) (hF : Faces U V D) (l : A →₀ ℤ) (s : Set X) (hs : IsClosed s)
    (hl : Inside U l s) : Inside V (D l) s := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := faces_supp D l b hb
  exact (hF a b hab).trans (closure_minimal (hl a ha) hs)

end OMA.P_mo_470913

open OMA.P_mo_470913 OMA.S_mo_470913 in
/-- Lower cut splits by preconnectedness and the intermediate value theorem; a boundary
coefficient is nonzero only on faces of simplices on both sides of the level, hence on the level. -/
theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  intro X _ A B C U V D d f T t c z w hf ht0 htT hAd hF hdD hDc hdz hz hw
  have hle : ∀ r : ℝ, IsClosed {x | f x ≤ r} := fun r => isClosed_le hf continuous_const
  have hge : ∀ r : ℝ, IsClosed {x | r ≤ f x} := fun r => isClosed_le continuous_const hf
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    unfold lowerCut at ha
    rw [Finsupp.filter_apply] at ha
    by_contra hn
    exact ha (if_neg hn)
  · intro a ha
    unfold lowerCut at ha
    rw [Finsupp.sub_apply, Finsupp.filter_apply] at ha
    by_cases hsub : U a ⊆ {x | f x ≤ t}
    · rw [if_pos hsub, sub_self] at ha; exact absurd rfl ha
    · intro y hy
      simp only [Set.mem_ofPred_eq]
      by_contra hyt
      push Not at hyt
      obtain ⟨x, hx, hxt⟩ : ∃ x ∈ U a, t < f x := by
        by_contra hc; push Not at hc; exact hsub hc
      have hpc := (hAd a).1
      have hivt := hpc.intermediate_value hy hx hf.continuousOn
      obtain ⟨p, hp, hpt⟩ := hivt ⟨hyt.le, hxt.le⟩
      have := (hAd a).2 ⟨p, hp, hpt⟩ x hx
      linarith
  · intro l ⟨hl1, hl2⟩
    simp only
    have hDl : Inside V (D l) {x | f x ≤ t} := inside_D U V D hF l _ (hle t) hl1
    have hDcl : Inside V (D (c - l)) {x | t ≤ f x} := inside_D U V D hF _ _ (hge t) hl2
    have hrep : D l + z = w - D (c - l) := by rw [map_sub, hDc]; abel
    refine ⟨?_, ?_, by abel, by rw [hrep]; abel⟩
    · intro b hb x hx
      have h1 : f x ≤ t := by
        rw [Finsupp.add_apply] at hb
        by_cases h : D l b = 0
        · rw [h, zero_add] at hb
          have := hz b hb hx; simp only [Set.mem_ofPred_eq] at this; linarith
        · exact hDl b h hx
      have h2 : t ≤ f x := by
        rw [hrep, Finsupp.sub_apply] at hb
        by_cases h : w b = 0
        · rw [h, zero_sub, neg_ne_zero] at hb
          exact hDcl b hb hx
        · have := hw b h hx; simp only [Set.mem_ofPred_eq] at this; linarith
      simp only [Set.mem_ofPred_eq]; linarith
    · rw [map_add, hdD, hdz, add_zero]
  · intro s l r hst ⟨hl1, hl2⟩ ⟨hr1, hr2⟩
    refine ⟨fun a ha x hx => ⟨?_, ?_⟩, by rw [map_sub]; abel⟩
    · by_cases h : (c - l) a = 0
      · have hr : (c - r) a ≠ 0 := by
          rw [Finsupp.sub_apply] at h ha ⊢; intro h'; apply ha; linarith
        have := hr2 a hr hx; simp only [Set.mem_ofPred_eq] at this; linarith
      · exact hl2 a h hx
    · by_cases h : r a = 0
      · have hl : l a ≠ 0 := by rw [Finsupp.sub_apply, h] at ha; intro h'; apply ha; rw [h']; rfl
        have := hl1 a hl hx; simp only [Set.mem_ofPred_eq] at this; linarith
      · exact hr1 a h hx

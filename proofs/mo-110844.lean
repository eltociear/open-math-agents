import OMAStatements.S_mo_110844
import Mathlib

namespace OMA.P_mo_110844
open OMA.S_mo_110844

theorem hodge_zero {d e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : hodge d e) : d = 0 ∧ e = 0 := by
  obtain ⟨u, v, hu, hv, H⟩ := h
  have := H v (-u) (by ring)
  have h1 : 0 ≤ v^2 * d := by positivity
  have h2 : 0 ≤ (-u)^2 * e := by positivity
  have h3 : v^2*d = 0 := by linarith
  have h4 : (-u)^2*e = 0 := by linarith
  have hv2 : v^2 ≠ 0 := by positivity
  have hu2 : (-u)^2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mpr (ne_of_gt hu))
  exact ⟨(mul_eq_zero.mp h3).resolve_left hv2, (mul_eq_zero.mp h4).resolve_left hu2⟩

end OMA.P_mo_110844

/-- Hodge forces a single branch curve with index one; then s is central of order two, so the normal closure is {1,s}, meeting H trivially. -/
theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  intro I _ d G _ H s K Y _ q hd hpos hh hfin hidx hsH hss hcos hcomm hq hker
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ, 0 < d i := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc
    linarith
  have huniq : ∀ j, j = i0 := by
    intro j
    by_contra hj
    have := (OMA.P_mo_110844.hodge_zero (hd j) (hd i0) (hh j i0 hj)).2
    omega
  have hK : ∀ i, K i = ⊤ := by
    intro i
    rw [huniq i]
    have := hfin i0 hi0
    by_contra hne
    have h1 : (K i0).index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
    have h0 : (K i0).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have hn : (0:ℤ) ≤ ((K i0).index : ℤ) - 1 := by omega
    have := (OMA.P_mo_110844.hodge_zero (hd i0) (mul_nonneg hn (hd i0))
      (hidx i0 inferInstance (by omega))).1
    omega
  set s0 := s i0 with hs0
  have central : ∀ g : G, g * s0 = s0 * g := by
    intro g
    rcases hcos i0 g with hg | hg
    · exact hcomm i0 ⟨g, hg⟩ (by rw [hK i0]; exact Subgroup.mem_top _)
    · have e : g * s0 * s0 = s0 * (g * s0) :=
        hcomm i0 ⟨g*s0, hg⟩ (by rw [hK i0]; exact Subgroup.mem_top _)
      exact mul_right_cancel (e.trans (mul_assoc s0 g s0).symm)
  have hN : (Subgroup.zpowers s0).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hc : Commute g (s0 ^ k) := (Commute.zpow_right (central g) k)
    rw [hc.eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers s0 k
  have hle : q.ker ≤ Subgroup.zpowers s0 := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    rw [huniq i]
    exact Subgroup.mem_zpowers _
  have hs2 : s0 ^ (2:ℤ) = 1 := by rw [zpow_two]; exact hss i0
  have hpow : ∀ k : ℤ, s0 ^ k = 1 ∨ s0 ^ k = s0 := by
    intro k
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
    · left; rw [zpow_mul, hs2, one_zpow]
    · right; rw [zpow_add_one, zpow_mul, hs2, one_zpow, one_mul]
  have hqs : q s0 = 1 := by
    have : s0 ∈ q.ker := by
      rw [hker]; exact Subgroup.subset_normalClosure ⟨i0, rfl⟩
    exact this
  refine ⟨hK, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro a ha
    have hk : (a : G) ∈ q.ker := ha
    obtain ⟨k, hk'⟩ := Subgroup.mem_zpowers_iff.mp (hle hk)
    rcases hpow k with h | h
    · ext; rw [← hk', h]; rfl
    · have ha2 : (a:G) = s0 := hk'.symm.trans h
      exact absurd (show s0 ∈ H by rw [← ha2]; exact a.2) (hsH i0)
  · intro y
    obtain ⟨g, rfl⟩ := hq y
    rcases hcos i0 g with hg | hg
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * s0, hg⟩, ?_⟩
      simp [hqs]

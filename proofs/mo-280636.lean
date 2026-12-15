import OMAStatements.S_mo_280636
import Mathlib

namespace OMA.P_mo_280636

open OMA.S_mo_280636
open scoped ContDiff

noncomputable def fe (ε : ℝ) (t : ℝ) : ℝ := t + ε * t * (1 - t)

noncomputable def ge (ε : ℝ) (y : ℝ) : ℝ := ((1 + ε) - Real.sqrt ((1 + ε) ^ 2 - 4 * ε * y)) / (2 * ε)

theorem fe_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fe ε) := by
  unfold fe; fun_prop

theorem diffeo (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) : IntervalDiffeomorphism (fe ε) (ge ε) := by
  have hD : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (1 - ε) ^ 2 ≤ (1 + ε) ^ 2 - 4 * ε * y ∧ (1 + ε) ^ 2 - 4 * ε * y ≤ (1 + ε) ^ 2 := by
    intro y hy
    constructor <;> nlinarith [hy.1, hy.2]
  refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, (fe_contDiff ε).contDiffOn⟩,
    ⟨{y | 0 < (1 + ε) ^ 2 - 4 * ε * y}, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro y hy
    simp only [Set.mem_setOf_eq]
    nlinarith [hy.1, hy.2]
  · unfold ge
    apply ContDiffOn.div_const
    apply ContDiffOn.sub contDiffOn_const
    apply ContDiffOn.sqrt (by fun_prop)
    intro y hy
    exact ne_of_gt hy
  · intro t ht
    simp only [fe, Set.mem_Icc] at ht ⊢
    have p1 := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have p2 := mul_nonneg (sub_nonneg.2 ht.2) (by nlinarith [ht.1, ht.2] : (0:ℝ) ≤ 1 - ε * t)
    constructor <;> nlinarith [p1, p2]
  · intro y hy
    obtain ⟨hlo, hhi⟩ := hD y hy
    have s1 : 1 - ε ≤ Real.sqrt ((1 + ε) ^ 2 - 4 * ε * y) := by
      have := Real.sqrt_le_sqrt hlo
      rwa [Real.sqrt_sq (by linarith)] at this
    have s2 : Real.sqrt ((1 + ε) ^ 2 - 4 * ε * y) ≤ 1 + ε := by
      have := Real.sqrt_le_sqrt hhi
      rwa [Real.sqrt_sq (by linarith)] at this
    simp only [ge, Set.mem_Icc]
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]
      linarith
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have hsq : (1 + ε) ^ 2 - 4 * ε * fe ε t = (1 + ε - 2 * ε * t) ^ 2 := by
      simp only [fe]; ring
    simp only [ge]
    rw [hsq, Real.sqrt_sq (by nlinarith)]
    field_simp
    ring
  · intro y hy
    obtain ⟨hlo, hhi⟩ := hD y hy
    have hDn : 0 ≤ (1 + ε) ^ 2 - 4 * ε * y := le_trans (sq_nonneg _) hlo
    set s := Real.sqrt ((1 + ε) ^ 2 - 4 * ε * y) with hs_def
    have hs : s ^ 2 = (1 + ε) ^ 2 - 4 * ε * y := Real.sq_sqrt hDn
    set u := ge ε y with hu_def
    have hu : 2 * ε * u = 1 + ε - s := by
      rw [hu_def, ge, ← hs_def]
      field_simp
      first | done | ring
    have key : 4 * ε * (fe ε u - y) = 0 := by
      simp only [fe]
      linear_combination (2 + 2 * ε - 2 * ε * u - (1 + ε - s)) * hu - hs
    have h4 : (4 * ε) ≠ 0 := by positivity
    have := (mul_eq_zero.1 key).resolve_left h4
    linarith

theorem supp (L : Coefficients)
    (hL : ∀ ε, 0 < ε → ε < 1 / 2 → Finsupp.mapDomain (pairMap (fe ε)) L = L)
    (π : ℝ × ℝ → ℝ) (hπ : ∀ f y, π (pairMap f y) = f (π y)) :
    ∀ x ∈ L.support, π x = 0 ∨ π x = 1 := by
  classical
  intro x hx
  by_contra hc
  rw [not_or] at hc
  have hex : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ y ∈ L.support, pairMap (fe ε) y = x := by
    intro ε hε
    have hx' : x ∈ (Finsupp.mapDomain (pairMap (fe ε)) L).support := by
      rw [hL ε hε.1 hε.2]; exact hx
    have := Finsupp.mapDomain_support hx'
    simpa [Finset.mem_image] using this
  choose! F hF1 hF2 using hex
  obtain ⟨a, ha, b, hb, hab, hFab⟩ :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).exists_ne_map_eq_of_mapsTo
      (t := (L.support : Set (ℝ × ℝ))) (fun ε hε => hF1 ε hε) L.support.finite_toSet
  have e1 := congrArg π (hF2 a ha)
  have e2 := congrArg π (hF2 b hb)
  rw [hπ] at e1 e2
  rw [hFab] at e1
  simp only [fe] at e1 e2
  have h3 : (a - b) * (π (F b) * (1 - π (F b))) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.1 h3 with h | h
  · exact hab (sub_eq_zero.1 h)
  · rcases mul_eq_zero.1 h with h | h
    · apply hc.1
      rw [← e2, h]; ring
    · apply hc.2
      have h5 : π (F b) = 1 := by linarith
      rw [← e2, h5]; ring

theorem no_data (B : BoundaryData) : False := by
  classical
  have hid : SmoothOnInterval id := ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiff_id.contDiffOn⟩
  have inv : ∀ f g, ContDiff ℝ ∞ f → IntervalDiffeomorphism f g →
      Finsupp.mapDomain (pairMap f) (B.left id) = B.left id ∧
      Finsupp.mapDomain (pairMap f) (B.right id) = B.right id := by
    intro f g hf hfg
    have h1 := B.natural id f hid hf
    have h2 := B.reparametrize id f g hid hfg
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hfe : ∀ ε, 0 < ε → ε < 1 / 2 →
      Finsupp.mapDomain (pairMap (fe ε)) (B.left id) = B.left id ∧
      Finsupp.mapDomain (pairMap (fe ε)) (B.right id) = B.right id :=
    fun ε h0 h1 => inv _ _ (fe_contDiff ε) (diffeo ε h0 h1)
  have hπ1 : ∀ f (y : ℝ × ℝ), (pairMap f y).1 = f y.1 := fun _ _ => rfl
  have hπ2 : ∀ f (y : ℝ × ℝ), (pairMap f y).2 = f y.2 := fun _ _ => rfl
  let T : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  have hsub : ∀ C : Coefficients,
      (∀ ε, 0 < ε → ε < 1 / 2 → Finsupp.mapDomain (pairMap (fe ε)) C = C) → C.support ⊆ T := by
    intro C hC x hx
    rcases supp C hC Prod.fst hπ1 x hx with h1 | h1 <;>
      rcases supp C hC Prod.snd hπ2 x hx with h2 | h2 <;>
      · obtain ⟨x1, x2⟩ := x
        simp only at h1 h2
        subst h1 h2
        simp [T]
  have hL := hsub _ (fun ε h0 h1 => (hfe ε h0 h1).1)
  have hR := hsub _ (fun ε h0 h1 => (hfe ε h0 h1).2)
  have marg : ∀ (C : Coefficients) (p : ℝ × ℝ → ℝ), C.support ⊆ T →
      Finsupp.mapDomain p C = ∑ x ∈ T, Finsupp.single (p x) (C x) := by
    intro C p hC
    rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset C hC _ (fun _ _ => Finsupp.single_zero _)]
  have hrow := congrArg (fun c : (ℝ →₀ ZMod 2) => c 0) (B.rowSum id hid)
  have hcol := congrArg (fun c : (ℝ →₀ ZMod 2) => c 0) (B.colSum id hid)
  rw [marg _ _ hL] at hrow
  rw [marg _ _ hR] at hcol
  have hb := B.boundary id hid
  have hb00 := congrArg (fun c : Coefficients => c (0, 0)) hb
  have hb01 := congrArg (fun c : Coefficients => c (0, 1)) hb
  simp [T, Finsupp.single_apply, diagonalPoint] at hrow hcol hb00 hb01
  -- flip symmetry
  have hσ : IntervalDiffeomorphism (fun t : ℝ => 1 - t) (fun t => 1 - t) := by
    have hs : SmoothOnInterval (fun t : ℝ => 1 - t) :=
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, by fun_prop⟩
    refine ⟨hs, hs, ?_, ?_, ?_, ?_⟩
    · intro t ht; simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
    · intro t ht; simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
    · intro t _; simp
    · intro t _; simp
  have hRσ := (inv _ _ (by fun_prop) hσ).2
  have hinj : Function.Injective (pairMap (fun t : ℝ => 1 - t)) := by
    intro x y h
    simp only [pairMap, Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
  have hsym := Finsupp.mapDomain_apply hinj (B.right id) (0, 1)
  rw [hRσ] at hsym
  have hp : pairMap (fun t : ℝ => 1 - t) (0, 1) = (1, 0) := by
    simp [pairMap]
  rw [hp] at hsym
  revert hrow hcol hb00 hb01 hsym
  generalize B.left id (0, 0) = a
  generalize B.left id (0, 1) = b
  generalize B.right id (0, 0) = c
  generalize B.right id (0, 1) = d
  generalize B.right id (1, 0) = e
  revert a b c d e
  decide

end OMA.P_mo_280636

/-- Invariance under the interval diffeomorphisms t ↦ t + εt(1-t) forces the data on the identity path onto {0,1}², where row/column sums, the boundary identity and the flip t ↦ 1-t are inconsistent mod 2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := fun ⟨B⟩ => OMA.P_mo_280636.no_data B

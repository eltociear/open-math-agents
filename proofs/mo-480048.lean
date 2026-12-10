import OMAStatements.S_mo_480048
import Mathlib

namespace OMA.Sol480048

open CategoryTheory CategoryTheory.Limits OMA.S_mo_480048
open scoped BigOperators

theorem isZero_singleton : IsZero Obj.singleton := by
  refine ⟨fun Y => ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, ?_⟩⟩, fun Y => ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, ?_⟩⟩⟩
  · intro f
    apply Subtype.ext
    funext t
    have ht : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [ht]
    exact f.property
  · intro f
    apply Subtype.ext
    funext t
    exact Subsingleton.elim (α := Fin 1) _ _

theorem id_pair_ne_zero : (𝟙 Obj.pair : Obj.pair ⟶ Obj.pair) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g : BasedHom Obj.pair Obj.pair => g.val (1 : Fin 2)) h
  change (1 : Fin 2) = 0 at h1
  exact absurd h1 (by decide)

theorem not_isIso_zero (Y : Obj) : ¬ IsIso (0 : Y ⟶ Obj.pair) := by
  intro h
  apply id_pair_ne_zero
  have h1 : inv (0 : Y ⟶ Obj.pair) ≫ (0 : Y ⟶ Obj.pair) = 𝟙 Obj.pair := IsIso.inv_hom_id _
  rw [← h1, comp_zero]

theorem ext_pair (f g : Obj.pair ⟶ Obj.pair)
    (h : f.val (1 : Fin 2) = g.val (1 : Fin 2)) : f = g := by
  apply Subtype.ext
  funext t
  have key : ∀ t : Fin 2, f.val t = g.val t := by
    rw [Fin.forall_fin_two]
    exact ⟨f.property.trans g.property.symm, h⟩
  exact key t

theorem simple_iff (X : Obj) : Simple X ↔ X = Obj.pair := by
  constructor
  · intro hX
    cases X with
    | pair => rfl
    | singleton =>
      exfalso
      have h1 : (𝟙 Obj.singleton : Obj.singleton ⟶ Obj.singleton) ≠ 0 :=
        (Simple.mono_isIso_iff_nonzero (𝟙 Obj.singleton)).mp inferInstance
      exact h1 (isZero_singleton.eq_of_src _ _)
  · intro hX
    subst hX
    constructor
    intro Y f _
    cases Y with
    | singleton =>
      have hf : f = 0 := isZero_singleton.eq_of_src _ _
      subst hf
      exact ⟨fun h => absurd h (not_isIso_zero _), fun h => absurd rfl h⟩
    | pair =>
      have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hcases (f.val (1 : Fin 2)) with h0 | h1
      · have hf : f = 0 := ext_pair f 0 h0
        subst hf
        exact ⟨fun h => absurd h (not_isIso_zero _), fun h => absurd rfl h⟩
      · have hf : f = 𝟙 Obj.pair := ext_pair f (𝟙 Obj.pair) h1
        subst hf
        exact ⟨fun _ => id_pair_ne_zero, fun _ => inferInstance⟩

theorem card_end_pair : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 := by
  decide

theorem loc : (𝟭 Obj).IsLocalization awayFromPair := by
  apply Functor.IsLocalization.for_id
  intro X Y f hf
  cases X with
  | pair => exact absurd rfl hf.1
  | singleton =>
    cases Y with
    | pair => exact absurd rfl hf.2
    | singleton =>
      have h : f = 𝟙 Obj.singleton := isZero_singleton.eq_of_src _ _
      subst h
      exact (MorphismProperty.isomorphisms.iff _).mpr inferInstance

theorem chainCount_le (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (m : ℕ) :
    chainCount D m ≤
      (Fintype.card D) ^ (m + 1) * (∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) ^ m := by
  unfold chainCount
  have hone : ∀ A B : D, Fintype.card (A ⟶ B) ≤ ∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y) := by
    intro A B
    have h1 : Fintype.card (A ⟶ B) ≤ ∑ Y : D, Fintype.card (A ⟶ Y) :=
      Finset.single_le_sum (f := fun Y : D => Fintype.card (A ⟶ Y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    have h2 : (∑ Y : D, Fintype.card (A ⟶ Y)) ≤ ∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y) :=
      Finset.single_le_sum (f := fun X : D => ∑ Y : D, Fintype.card (X ⟶ Y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
    exact h1.trans h2
  calc ∑ X : Fin (m + 1) → D, ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ)
      ≤ ∑ _X : Fin (m + 1) → D, (∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) ^ m := by
        apply Finset.sum_le_sum
        intro X _
        calc ∏ j : Fin m, Fintype.card (X j.castSucc ⟶ X j.succ)
            ≤ ∏ _j : Fin m, (∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) :=
              Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hone _ _)
          _ = _ := by simp
    _ = _ := by simp

theorem part5 (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ,
      L = (Fintype.card D + 1) * ((∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) + 1) := ⟨_, rfl⟩
  have hcc : ∀ m, chainCount D (m + 1) ≤ L ^ (m + 2) := by
    intro m
    calc chainCount D (m + 1)
        ≤ (Fintype.card D) ^ (m + 2) * (∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) ^ (m + 1) :=
          chainCount_le D (m + 1)
      _ ≤ (Fintype.card D + 1) ^ (m + 2) *
            ((∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) + 1) ^ (m + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
            ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
      _ = L ^ (m + 2) := by rw [hL, mul_pow]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(L : ℝ)) := ⟨_, rfl⟩
  have hepos : 0 < e := he ▸ Real.exp_pos _
  have hexp : Real.exp (L : ℝ) * e = 1 := by
    rw [he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hLe : (L : ℝ) * e ≤ 1 := by
    have h1 : (L : ℝ) + 1 ≤ Real.exp L := Real.add_one_le_exp _
    nlinarith [hepos]
  have hs : 0 < e / 2 := by positivity
  have hLs : (L : ℝ) * (e / 2) ≤ 1 / 2 := by linarith
  have hLs0 : 0 ≤ (L : ℝ) * (e / 2) := by positivity
  have hnonneg : ∀ m, 0 ≤ noguchiTerms D (e / 2) m := by
    intro m
    unfold noguchiTerms
    positivity
  have hle : ∀ m, noguchiTerms D (e / 2) m ≤ ((L : ℝ) / 2) * ((1 : ℝ) / 2) ^ m := by
    intro m
    unfold noguchiTerms
    have hpow : 0 ≤ (e / 2) ^ (m + 1) := by positivity
    have hc0 : (0 : ℝ) ≤ (chainCount D (m + 1) : ℝ) := Nat.cast_nonneg _
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hdiv : (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (chainCount D (m + 1) : ℝ) :=
      div_le_self hc0 hm1
    have hcr : (chainCount D (m + 1) : ℝ) ≤ (L : ℝ) ^ (m + 2) := by
      exact_mod_cast hcc m
    have hgeo : ((L : ℝ) * (e / 2)) ^ (m + 1) ≤ ((1 : ℝ) / 2) ^ (m + 1) :=
      pow_le_pow_left₀ hLs0 hLs _
    calc (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * (e / 2) ^ (m + 1)
        ≤ (L : ℝ) ^ (m + 2) * (e / 2) ^ (m + 1) :=
          mul_le_mul (hdiv.trans hcr) le_rfl hpow (by positivity)
      _ = (L : ℝ) * ((L : ℝ) * (e / 2)) ^ (m + 1) := by ring
      _ ≤ (L : ℝ) * ((1 : ℝ) / 2) ^ (m + 1) := mul_le_mul_of_nonneg_left hgeo hL0
      _ = ((L : ℝ) / 2) * ((1 : ℝ) / 2) ^ m := by ring
  have hgs : Summable (fun m : ℕ => ((L : ℝ) / 2) * ((1 : ℝ) / 2) ^ m) :=
    summable_geometric_two.mul_left _
  have hsum : Summable (noguchiTerms D (e / 2)) :=
    Summable.of_nonneg_of_le hnonneg hle hgs
  have htsum : (∑' m, noguchiTerms D (e / 2) m) ≤ (L : ℝ) := by
    calc (∑' m, noguchiTerms D (e / 2) m)
        ≤ ∑' m : ℕ, ((L : ℝ) / 2) * ((1 : ℝ) / 2) ^ m := hsum.tsum_le_tsum hle hgs
      _ = (L : ℝ) := by rw [tsum_mul_left, tsum_geometric_two]; ring
  have hnog : noguchi D (e / 2) ≤ Real.exp (L : ℝ) := Real.exp_le_exp.mpr htsum
  refine ⟨e / 2, hs, hsum, ?_⟩
  have hlt1 : (2 : ℝ) ^ (-(e / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hge : 1 - e / 2 ≤ (2 : ℝ) ^ (-(e / 2)) := by
    rw [Real.rpow_def_of_pos two_pos]
    have h1 : Real.log 2 * (-(e / 2)) + 1 ≤ Real.exp (Real.log 2 * (-(e / 2))) :=
      Real.add_one_le_exp _
    have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos two_pos
    nlinarith [hepos]
  have hpos : 0 < 1 - (2 : ℝ) ^ (-(e / 2)) := by linarith
  have hlt : 1 - (2 : ℝ) ^ (-(e / 2)) < e := by linarith
  have hinv : e⁻¹ < (1 - (2 : ℝ) ^ (-(e / 2)))⁻¹ := (inv_lt_inv₀ hepos hpos).mpr hlt
  have hee : e⁻¹ = Real.exp (L : ℝ) := by
    rw [he, Real.exp_neg, inv_inv]
  have heul : eulerFactor (e / 2) = (1 - (2 : ℝ) ^ (-(e / 2)))⁻¹ := by
    unfold eulerFactor
    rw [card_end_pair]
    norm_num
  intro heq
  rw [heul] at heq
  linarith

end OMA.Sol480048

theorem OMA.solution : type_of% @OMA.S_mo_480048.main :=
  ⟨OMA.Sol480048.isZero_singleton, OMA.Sol480048.simple_iff, OMA.Sol480048.card_end_pair,
    OMA.Sol480048.loc, fun D => OMA.Sol480048.part5 D⟩

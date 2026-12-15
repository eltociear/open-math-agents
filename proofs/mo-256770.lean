import OMAStatements.S_mo_256770
import Mathlib

namespace OMA.P_mo_256770

open OMA.S_mo_256770

variable {N : ℕ}

lemma mem_cyl {k : ℕ} {ω z : Fin N → Bool} :
    z ∈ cylinder k ω ↔ ∀ i : Fin N, i.val < k → z i = ω i := by
  simp [cylinder]

lemma self_mem (k : ℕ) (ω : Fin N → Bool) : ω ∈ cylinder k ω := mem_cyl.2 (fun _ _ => rfl)

lemma cyl_eq {k j : ℕ} {ω ω' : Fin N → Bool} (h : ω' ∈ cylinder k ω) (hj : j ≤ k) :
    cylinder j ω' = cylinder j ω := by
  ext z
  simp only [mem_cyl]
  rw [mem_cyl] at h
  constructor
  · intro hz i hi; rw [hz i hi, h i (by omega)]
  · intro hz i hi; rw [hz i hi, h i (by omega)]

lemma mem_symm {k : ℕ} {ω ω' : Fin N → Bool} (h : ω' ∈ cylinder k ω) : ω ∈ cylinder k ω' := by
  rw [mem_cyl] at *; intro i hi; exact (h i hi).symm

lemma card_pos' (k : ℕ) (ω : Fin N → Bool) : 0 < (cylinder k ω).card :=
  Finset.card_pos.2 ⟨ω, self_mem k ω⟩

lemma condExp_congr (h : (Fin N → Bool) → ℝ) {k j : ℕ} {ω ω' : Fin N → Bool}
    (hm : ω' ∈ cylinder k ω) (hj : j ≤ k) : condExp h j ω' = condExp h j ω := by
  unfold condExp; rw [cyl_eq hm hj]

lemma condExp_N (h : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) : condExp h N ω = h ω := by
  have : cylinder N ω = {ω} := by
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz; funext i; exact (mem_cyl.1 hz) i i.isLt
    · rintro rfl; exact self_mem N z
  simp [condExp, this]

lemma condExp_zero (h : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) :
    condExp h 0 ω = expectation h := by
  have : cylinder 0 ω = Finset.univ := by
    ext z; simp [mem_cyl]
  simp [condExp, expectation, this]

lemma abs_condExp (f : (Fin N → Bool) → ℝ) (k : ℕ) (ω : Fin N → Bool) :
    |condExp f k ω| ≤ condExp (fun x => |f x|) k ω := by
  unfold condExp
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((cylinder k ω).card : ℝ))]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

def fl (i0 : Fin N) (z : Fin N → Bool) : Fin N → Bool := Function.update z i0 (!z i0)

lemma fl_fl (i0 : Fin N) (z : Fin N → Bool) : fl i0 (fl i0 z) = z := by
  simp [fl]

lemma fl_mem {k : ℕ} (i0 : Fin N) {z w : Fin N → Bool} (hz : z ∈ cylinder k w) :
    fl i0 z ∈ cylinder k (fl i0 w) := by
  rw [mem_cyl] at *
  intro i hi
  by_cases e : i = i0
  · subst e; simp [fl, hz i hi]
  · simp [fl, Function.update_of_ne e, hz i hi]

lemma card_pred (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (ω : Fin N → Bool) :
    ((cylinder (k - 1) ω).card : ℝ) ≤ 2 * (cylinder k ω).card := by
  set i0 : Fin N := ⟨k - 1, by omega⟩ with hi0
  have hsub : cylinder (k - 1) ω ⊆ cylinder k ω ∪ cylinder k (fl i0 ω) := by
    intro z hz
    rw [mem_cyl] at hz
    rw [Finset.mem_union, mem_cyl, mem_cyl]
    by_cases hz0 : z i0 = ω i0
    · left
      intro i hi
      by_cases e : i.val < k - 1
      · exact hz i e
      · have : i = i0 := Fin.ext (by simp [i0]; omega)
        subst this; exact hz0
    · right
      intro i hi
      by_cases e : i = i0
      · subst e
        simp only [fl, Function.update_self]
        revert hz0; cases z i0 <;> cases ω i0 <;> simp
      · simp only [fl, Function.update_of_ne e]
        exact hz i (by have : i.val ≠ k - 1 := fun h => e (Fin.ext h); omega)
  have hcard : (cylinder k (fl i0 ω)).card = (cylinder k ω).card := by
    apply Finset.card_nbij' (fl i0) (fl i0)
    · intro z hz; have := fl_mem i0 (Finset.mem_coe.1 hz); rw [fl_fl] at this; exact this
    · intro z hz; exact fl_mem i0 (Finset.mem_coe.1 hz)
    · intro z _; exact fl_fl i0 z
    · intro z _; exact fl_fl i0 z
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hcard] at this
  have : (cylinder (k - 1) ω).card ≤ 2 * (cylinder k ω).card := by omega
  exact_mod_cast this

lemma ce_le_two (f : (Fin N → Bool) → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (ω : Fin N → Bool) :
    condExp (fun x => |f x|) k ω ≤ 2 * condExp (fun x => |f x|) (k - 1) ω := by
  unfold condExp
  have hS : ∑ ω' ∈ cylinder k ω, |f ω'| ≤ ∑ ω' ∈ cylinder (k - 1) ω, |f ω'| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz; rw [mem_cyl] at *; intro i hi; exact hz i (by omega)
    · intro _ _ _; exact abs_nonneg _
  have hc := card_pred k hk1 hkN ω
  have h1 : (0:ℝ) < (cylinder k ω).card := by exact_mod_cast card_pos' k ω
  have h2 : (0:ℝ) < (cylinder (k - 1) ω).card := by exact_mod_cast card_pos' (k - 1) ω
  have hS0 : 0 ≤ ∑ ω' ∈ cylinder k ω, |f ω'| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [div_le_iff₀ h1, mul_comm, ← mul_assoc, ← mul_div_assoc, le_div_iff₀ h2]
  nlinarith

lemma tau_spec (f : (Fin N → Bool) → ℝ) (lam : ℝ) (ω : Fin N → Bool) :
    (stoppingTime f lam ω ≤ N →
      lam < condExp (fun x => |f x|) (stoppingTime f lam ω) ω) ∧
    (∀ j, j < stoppingTime f lam ω → j ≤ N → condExp (fun x => |f x|) j ω ≤ lam) ∧
    stoppingTime f lam ω ≤ N + 1 := by
  unfold stoppingTime
  split_ifs with h
  · refine ⟨fun _ => (Nat.find_spec h).2, fun j hj hjN => ?_, ?_⟩
    · by_contra hc
      exact Nat.find_min h hj ⟨hjN, lt_of_not_ge hc⟩
    · have := (Nat.find_spec h).1; omega
  · refine ⟨fun h' => by omega, fun j _ hjN => ?_, le_rfl⟩
    by_contra hc
    exact h ⟨j, hjN, lt_of_not_ge hc⟩

lemma tau_eq (f : (Fin N → Bool) → ℝ) (lam : ℝ) (ω : Fin N → Bool) (t : ℕ) (ht : t ≤ N + 1)
    (h1 : t ≤ N → lam < condExp (fun x => |f x|) t ω)
    (h2 : ∀ j, j < t → j ≤ N → condExp (fun x => |f x|) j ω ≤ lam) :
    stoppingTime f lam ω = t := by
  obtain ⟨s1, s2, s3⟩ := tau_spec f lam ω
  rcases lt_trichotomy (stoppingTime f lam ω) t with hl | he | hg
  · have := h2 _ hl (by omega); have := s1 (by omega); linarith
  · exact he
  · have := s2 t hg (by omega); have := h1 (by omega); linarith

lemma tau_stable (f : (Fin N → Bool) → ℝ) (lam : ℝ) {ω ω' : Fin N → Bool}
    (hm : ω' ∈ cylinder (min (stoppingTime f lam ω) N) ω) :
    stoppingTime f lam ω' = stoppingTime f lam ω := by
  obtain ⟨s1, s2, s3⟩ := tau_spec f lam ω
  apply tau_eq f lam ω' _ s3
  · intro hT
    rw [condExp_congr _ hm (by omega)]
    exact s1 hT
  · intro j hj hjN
    rw [condExp_congr _ hm (by omega)]
    exact s2 j hj hjN

lemma sum_condExp (σ : (Fin N → Bool) → ℕ) (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (hσ : ∀ ω ω', ω' ∈ cylinder (σ ω) ω → σ ω' = σ ω)
    (hP : ∀ ω ω', ω' ∈ cylinder (σ ω) ω → (P ω' ↔ P ω))
    (h : (Fin N → Bool) → ℝ) :
    ∑ ω ∈ Finset.univ.filter P, condExp h (σ ω) ω = ∑ ω ∈ Finset.univ.filter P, h ω := by
  have key : ∀ ω, condExp h (σ ω) ω =
      ∑ ω' ∈ cylinder (σ ω) ω, h ω' / (cylinder (σ ω) ω).card := by
    intro ω; unfold condExp; rw [Finset.sum_div]
  rw [Finset.sum_congr rfl (fun ω _ => key ω)]
  rw [Finset.sum_comm' (t' := Finset.univ.filter P) (s' := fun ω' => cylinder (σ ω') ω')]
  · apply Finset.sum_congr rfl
    intro ω' _
    rw [Finset.sum_congr rfl (g := fun _ => h ω' / (cylinder (σ ω') ω').card)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have : (0:ℝ) < (cylinder (σ ω') ω').card := by exact_mod_cast card_pos' _ _
      field_simp
    · intro ω hω
      have e := hσ ω' ω hω
      rw [e, cyl_eq hω le_rfl]
  · intro ω ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hm⟩
      have e := hσ ω ω' hm
      refine ⟨?_, (hP ω ω' hm).2 hp⟩
      rw [e]; exact mem_symm hm
    · rintro ⟨hm, hp⟩
      have e := hσ ω' ω hm
      refine ⟨(hP ω' ω hm).2 hp, ?_⟩
      rw [e]; exact mem_symm hm

end OMA.P_mo_256770

open OMA.S_mo_256770 OMA.P_mo_256770 in
/-- Stability of the stopping time on its stopping cylinders gives the tower identity
∑ E_τ(h) = ∑ h; the 2λ bound uses that a level-k cylinder is half of its parent. -/
theorem OMA.solution : type_of% @OMA.S_mo_256770.main := by
  intro N f lam hlam hE
  dsimp only
  have hstab : ∀ ω ω', ω' ∈ cylinder (min (stoppingTime f lam ω) N) ω →
      stoppingTime f lam ω' = stoppingTime f lam ω := fun ω ω' hm => tau_stable f lam hm
  have hmstab : ∀ ω ω', ω' ∈ cylinder (min (stoppingTime f lam ω) N) ω →
      min (stoppingTime f lam ω') N = min (stoppingTime f lam ω) N := by
    intro ω ω' hm; rw [hstab ω ω' hm]
  have hcardpos : (0:ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have htower : ∀ (P : (Fin N → Bool) → Prop) [DecidablePred P],
      (∀ ω ω', ω' ∈ cylinder (min (stoppingTime f lam ω) N) ω → (P ω' ↔ P ω)) →
      ∀ h : (Fin N → Bool) → ℝ,
      ∑ ω ∈ Finset.univ.filter P, condExp h (min (stoppingTime f lam ω) N) ω =
        ∑ ω ∈ Finset.univ.filter P, h ω := by
    intro P _ hP h
    exact sum_condExp (fun ω => min (stoppingTime f lam ω) N) P hmstab hP h
  have hgabs : ∀ ω, |goodPart f lam ω| ≤
      condExp (fun x => |f x|) (min (stoppingTime f lam ω) N) ω := fun ω => abs_condExp f _ ω
  have hsumg : ∑ ω, |goodPart f lam ω| ≤ ∑ ω, |f ω| := by
    have := htower (fun _ => True) (fun _ _ _ => Iff.rfl) (fun x => |f x|)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [← this]
    exact Finset.sum_le_sum (fun ω _ => hgabs ω)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; unfold badPart; ring
  · intro ω
    obtain ⟨s1, s2, s3⟩ := tau_spec f lam ω
    unfold goodPart
    by_cases hT : stoppingTime f lam ω ≤ N
    · rw [min_eq_left hT]
      have hlt := s1 hT
      rcases Nat.eq_zero_or_pos (stoppingTime f lam ω) with h0 | hpos
      · rw [h0, condExp_zero] at hlt; linarith
      · have h1 := ce_le_two f _ hpos hT ω
        have h2 := s2 (stoppingTime f lam ω - 1) (by omega) (by omega)
        have h3 := abs_condExp f (stoppingTime f lam ω) ω
        linarith
    · rw [min_eq_right (by omega)]
      have h2 := s2 N (by omega) le_rfl
      have h3 := abs_condExp f N ω
      linarith
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hω
    unfold badPart goodPart
    rw [min_eq_right hω.le, condExp_N]; ring
  · have hB : lam * ((Finset.univ.filter (fun ω => stoppingTime f lam ω ≤ N)).card : ℝ) ≤
        ∑ ω, |f ω| := by
      have h1 := htower (fun ω => stoppingTime f lam ω ≤ N)
        (fun ω ω' hm => by rw [hstab ω ω' hm]) (fun x => |f x|)
      calc lam * ((Finset.univ.filter (fun ω => stoppingTime f lam ω ≤ N)).card : ℝ)
          = ∑ ω ∈ Finset.univ.filter (fun ω => stoppingTime f lam ω ≤ N), lam := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => stoppingTime f lam ω ≤ N),
              condExp (fun x => |f x|) (min (stoppingTime f lam ω) N) ω := by
            apply Finset.sum_le_sum
            intro ω hω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rw [min_eq_left hω]
            exact ((tau_spec f lam ω).1 hω).le
        _ = _ := h1
        _ ≤ ∑ ω, |f ω| := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _; exact abs_nonneg _
    unfold expectation
    rw [← mul_div_assoc]
    gcongr
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hm : min (stoppingTime f lam ω) N = stoppingTime f lam ω := min_eq_left hω
    have hsum : ∑ ω' ∈ cylinder (stoppingTime f lam ω) ω, badPart f lam ω' = 0 := by
      rw [Finset.sum_congr rfl (g := fun ω' => f ω' - condExp f (stoppingTime f lam ω) ω)]
      · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        unfold condExp
        have : (0:ℝ) < (cylinder (stoppingTime f lam ω) ω).card := by
          exact_mod_cast card_pos' _ _
        field_simp
        ring
      · intro ω' hω'
        have hω'' : ω' ∈ cylinder (min (stoppingTime f lam ω) N) ω := by rw [hm]; exact hω'
        unfold badPart goodPart
        rw [hmstab ω ω' hω'', hm, condExp_congr f hω'' (by rw [hm])]
    unfold condExp
    rw [hsum, zero_div]
  · unfold expectation
    gcongr
  · unfold expectation
    have : ∑ ω, |badPart f lam ω| ≤ ∑ ω, |f ω| + ∑ ω, |goodPart f lam ω| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      unfold badPart
      exact abs_sub _ _
    rw [← mul_div_assoc]
    gcongr
    linarith

import OMAStatements.S_mo_484138
import Mathlib

namespace OMA.P_mo_484138

open OMA.S_mo_484138

theorem part1 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hDG : IsDGAlgebra A gr d) (hac : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    IsDGAlgebra A (truncLe0 A gr d) d ∧
    IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
    (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
    ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
      (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
      (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
        ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
      (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
      (∀ h : H0, ∃ x : Z0, π x = h) ∧
      (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
        IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  obtain ⟨h1, hmul, hdd, hdgr, hleib⟩ := hDG
  have hd1 : d 1 = 0 := by
    have h := hleib 0 1 1 h1
    simpa using h
  have hL0 : ∀ a b : A, a ∈ gr 0 → d (a * b) = d a * b + a * d b := by
    intro a b ha
    have h := hleib 0 a b ha
    simpa using h
  have hLm : ∀ a b : A, a ∈ gr (-1) → d (a * b) = d a * b - a * d b := by
    intro a b ha
    have h := hleib (-1) a b ha
    rw [if_neg (by decide)] at h
    rw [h, sub_eq_add_neg]
  have hT0 : ∀ x : A, x ∈ truncLe0 A gr d 0 ↔ x ∈ gr 0 ∧ d x = 0 := by
    intro x
    unfold truncLe0
    rw [if_neg (lt_irrefl _), if_pos rfl]
    exact Iff.rfl
  have hTn : ∀ n : ℤ, n < 0 → truncLe0 A gr d n = gr n := by
    intro n hn
    unfold truncLe0
    rw [if_pos hn]
  have hTp : ∀ n : ℤ, 0 < n → truncLe0 A gr d n = ⊥ := by
    intro n hn
    unfold truncLe0
    rw [if_neg (by omega), if_neg (by omega)]
  have hsub : ∀ (n : ℤ) (x : A), x ∈ truncLe0 A gr d n → x ∈ gr n := by
    intro n x hx
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [hTn n hn] at hx; exact hx
    · subst hn; exact ((hT0 x).1 hx).1
    · rw [hTp n hn, AddSubgroup.mem_bot] at hx
      rw [hx]; exact zero_mem _
  have em1 : (-1 : ℤ) + 1 = 0 := by norm_num
  have e00 : (0 : ℤ) + 0 = 0 := by norm_num
  have em0 : (-1 : ℤ) + 0 = -1 := by norm_num
  have e0m : (0 : ℤ) + -1 = -1 := by norm_num
  refine ⟨⟨(hT0 1).2 ⟨h1, hd1⟩, ?_, hdd, ?_, fun m a b ha => hleib m a b (hsub m a ha)⟩,
    ⟨fun n x hx => hsub n x hx, fun x => rfl⟩, ?_, ?_⟩
  · intro m n a b ha hb
    rcases lt_trichotomy m 0 with hm | hm | hm
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · rw [hTn _ (by omega)]; exact hmul m n a b (hsub m a ha) (hsub n b hb)
      · rw [hTn _ (by omega)]; exact hmul m n a b (hsub m a ha) (hsub n b hb)
      · rw [hTp n hn, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · rw [hTn _ (by omega)]; exact hmul m n a b (hsub m a ha) (hsub n b hb)
      · subst hm; subst hn
        rw [hT0] at ha hb
        rw [e00, hT0]
        refine ⟨?_, ?_⟩
        · have h := hmul 0 0 a b ha.1 hb.1
          rw [e00] at h; exact h
        · rw [hL0 a b ha.1, ha.2, hb.2]; simp
      · rw [hTp n hn, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · rw [hTp m hm, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _
  · intro n x hx
    rcases lt_trichotomy n (-1) with hn | hn | hn
    · rw [hTn _ (by omega)]; exact hdgr n x (hsub n x hx)
    · subst hn
      have h := hdgr (-1) x (hsub _ x hx)
      rw [em1] at h ⊢
      exact (hT0 _).2 ⟨h, hdd x⟩
    · rcases lt_trichotomy n 0 with h0 | h0 | h0
      · omega
      · subst h0
        rw [hT0] at hx
        rw [hx.2]; exact zero_mem _
      · rw [hTp n h0, AddSubgroup.mem_bot] at hx
        rw [hx, map_zero]; exact zero_mem _
  · intro n
    constructor
    · rintro x hx hdx ⟨y', hy', hy'x⟩
      have hy'x' : d y' = x := hy'x
      rcases lt_trichotomy n 0 with hn | hn | hn
      · exact ⟨y', by rw [hTn _ (by omega)]; exact hy', hy'x'⟩
      · subst hn
        exact ⟨y', by rw [hTn _ (by norm_num)]; exact hy', hy'x'⟩
      · rw [hTp n hn, AddSubgroup.mem_bot] at hx
        exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
    · intro x' hx' hdx'
      rcases lt_trichotomy n 0 with hn | hn | hn
      · exact ⟨x', by rw [hTn n hn]; exact hx', hdx', 0, zero_mem _, by simp⟩
      · subst hn
        exact ⟨x', (hT0 x').2 ⟨hx', hdx'⟩, hdx', 0, zero_mem _, by simp⟩
      · obtain ⟨y, hy, hyx⟩ := hac n (by omega) x' hx' hdx'
        exact ⟨0, zero_mem _, map_zero _, y, hy, by simp [hyx]⟩
  · let Z0 : Subring A :=
      { carrier := {x | x ∈ gr 0 ∧ d x = 0}
        mul_mem' := by
          intro a b ha hb
          refine ⟨?_, ?_⟩
          · have h := hmul 0 0 a b ha.1 hb.1
            rw [e00] at h; exact h
          · rw [hL0 a b ha.1, ha.2, hb.2]; simp
        one_mem' := ⟨h1, hd1⟩
        add_mem' := by
          intro a b ha hb
          exact ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨zero_mem _, map_zero _⟩
        neg_mem' := by
          intro a ha
          exact ⟨neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩ }
    have hZ : ∀ x : Z0, (x : A) ∈ gr 0 ∧ d (x : A) = 0 := fun x => x.2
    let c : RingCon Z0 :=
      { r := fun x y => ∃ u : A, u ∈ gr (-1) ∧ d u = (x : A) - (y : A)
        iseqv := by
          refine ⟨?_, ?_, ?_⟩
          · intro x; exact ⟨0, zero_mem _, by simp⟩
          · rintro x y ⟨u, hu, e⟩
            exact ⟨-u, neg_mem hu, by rw [map_neg, e]; abel⟩
          · rintro x y z ⟨u, hu, e⟩ ⟨v, hv, e'⟩
            exact ⟨u + v, add_mem hu hv, by rw [map_add, e, e']; abel⟩
        add' := by
          rintro w x y z ⟨u, hu, e⟩ ⟨v, hv, e'⟩
          refine ⟨u + v, add_mem hu hv, ?_⟩
          rw [map_add, e, e']
          push_cast
          abel
        mul' := by
          rintro w x y z ⟨u, hu, e⟩ ⟨v, hv, e'⟩
          refine ⟨u * (y : A) + (x : A) * v, add_mem ?_ ?_, ?_⟩
          · have h := hmul (-1) 0 u y hu (hZ y).1
            rw [em0] at h; exact h
          · have h := hmul 0 (-1) x v (hZ x).1 hv
            rw [e0m] at h; exact h
          · rw [map_add, hLm u y hu, hL0 x v (hZ x).1, (hZ y).2, (hZ x).2, e, e']
            push_cast
            noncomm_ring }
    have hc : ∀ x y : Z0, c.mk' x = c.mk' y ↔ ∃ u : A, u ∈ gr (-1) ∧ d u = (x : A) - (y : A) :=
      fun x y => RingCon.eq c
    refine ⟨Z0, c.Quotient, inferInstance, c.mk', ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [hT0]
      exact Iff.rfl
    · intro x y hy
      have hdy0 : d y ∈ gr 0 := by
        have h := hdgr (-1) y hy
        rw [em1] at h; exact h
      refine ⟨⟨d y, ⟨hdy0, hdd y⟩⟩, rfl, ?_⟩
      rw [hc]
      exact ⟨y, hy, by push_cast; abel⟩
    · intro x hx
      have h0 : c.mk' x = c.mk' 0 := by rw [hx, map_zero]
      obtain ⟨u, hu, e⟩ := (hc x 0).1 h0
      exact ⟨u, hu, by simpa using e⟩
    · intro h
      obtain ⟨x, rfl⟩ := Quotient.exists_rep h
      exact ⟨x, rfl⟩
    · intro n hn
      constructor
      · intro x hx hdx
        rcases lt_or_gt_of_ne hn with h | h
        · obtain ⟨y, hy, e⟩ := hac n hn x (hsub n x hx) hdx
          exact ⟨y, by rw [hTn _ (by omega)]; exact hy, e⟩
        · rw [hTp n h, AddSubgroup.mem_bot] at hx
          exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
      · intro x hx _
        have hx0 : x = 0 := by simpa [concDeg0, hn] using hx
        exact ⟨0, zero_mem _, by simp [hx0]⟩

end OMA.P_mo_484138

open OMA.S_mo_484138 OMA.P_mo_484138 in
/-- Truncation is checked degree by degree, H^0 is the quotient of the degree-0 cocycles by the ring congruence of coboundaries, the counterexample is the integers with every graded piece the whole ring and zero differential, and the lifted section is d∘σ∘s + σ∘s∘d. -/
theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨fun A _ gr d hDG hac => part1 A gr d hDG hac, ?_, ?_⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ?_, ?_, ?_⟩
    · refine ⟨AddSubgroup.mem_top _, fun _ _ _ _ _ _ => AddSubgroup.mem_top _, fun x => rfl,
        fun _ _ _ => AddSubgroup.mem_top _, fun m a b _ => ?_⟩
      split_ifs <;> simp
    · intro h
      obtain ⟨y, -, hy⟩ := h 1 (AddSubgroup.mem_top _) rfl
      simp at hy
    · intro H0 _ φ hφ hiso
      have hφ1 : φ 1 ∈ concDeg0 H0 1 := hφ.1 1 1 (AddSubgroup.mem_top _)
      have h10 : φ 1 = 0 := by simpa [concDeg0] using hφ1
      obtain ⟨y, -, hy⟩ := hiso.1 1 (AddSubgroup.mem_top _) rfl ⟨0, zero_mem _, by rw [h10]; rfl⟩
      simp at hy
  · intro R _ B C _ _ _ _ dB dC p σ hB hC hp hσ hcon
    obtain ⟨s, hs⟩ := hcon
    refine ⟨fun n c hc => ⟨s n c, ?_⟩,
      fun n => (dB n).comp ((σ n).comp (s n)) + (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))),
      ?_, ?_⟩
    · have h := hs n c
      rw [hc, map_zero, add_zero] at h
      exact h
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hp, hσ, hσ]
      exact hs n c
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hB, hC]
      simp

import OMAStatements.S_mo_193604
import Mathlib

namespace OMA.P_mo_193604
open OMA.S_mo_193604

lemma sumFin_eq : ∀ (m : Nat) (f : Fin m → Int), sumFin m f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | m + 1, f => by rw [sumFin, sumFin_eq m, Fin.sum_univ_castSucc]

lemma sum_par (m : Nat) (v : Fin m → Int) (c : Int) (h : ∀ i, v i % 2 = c) :
    (∑ i, v i) % 2 = (m * c) % 2 := by
  rw [Finset.sum_int_mod]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma wl_sum_even (n : Nat) (hn : 1 ≤ n) (v : Fin (2 * n) → Int) (hv : InWeightLattice n v) :
    (∑ i, v i) % 2 = 0 := by
  rw [sum_par (2 * n) v (v ⟨0, by omega⟩ % 2) (fun i => hv i _)]
  push_cast
  rw [show 2 * (n : Int) * (v ⟨0, by omega⟩ % 2) = 2 * ((n : Int) * (v ⟨0, by omega⟩ % 2)) by ring]
  simp

lemma phi1_false {n : Nat} (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    phi1 hn v = false ↔ v ⟨0, by omega⟩ % 2 = 0 := by
  simp [phi1]

lemma phi2_false {n : Nat} (v : Fin (2 * n) → Int) :
    phi2 v = false ↔ (∑ i, v i) % 4 = 0 := by
  simp [phi2, sumFin_eq]

lemma flip_sum (n : Nat) (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    (∑ i, outerFlip v i) = (∑ i, v i) - 2 * v ⟨2 * n - 1, by omega⟩ := by
  have e : ∀ i, outerFlip v i = v i + (if (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) = i then -2 * v i else 0) := by
    intro i
    simp only [outerFlip]
    by_cases h : i.val + 1 = 2 * n
    · have : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by simp; omega)
      rw [if_pos h, if_pos this]; ring
    · have : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ≠ i := fun h' => h (by rw [← h']; simp; omega)
      rw [if_neg h, if_neg this]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp; ring

lemma flip_zero (n : Nat) (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    outerFlip v ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
  simp only [outerFlip]; rw [if_neg (by simp; omega)]

lemma even_mod8 (x : Int) (h : x % 2 = 0) : 8 ∣ x * x - 2 * x := by
  obtain ⟨u, rfl⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero h
  rcases Int.emod_two_eq_zero_or_one u with hu | hu
  · obtain ⟨k, rfl⟩ : 2 ∣ u := Int.dvd_of_emod_eq_zero hu
    exact ⟨2 * k * k - k, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    subst hk
    exact ⟨(2 * k + 1) * k, by ring⟩

lemma no_norm4 (n : Nat) (hn : 3 ≤ n) (v : Fin (2 * n) → Int) (hv : InWeightLattice n v)
    (h : v ⟨0, by omega⟩ % 2 = 1 ∨ (∑ i, v i) % 4 = 0) : normSq v ≠ 4 := by
  unfold normSq dotInt
  rw [sumFin_eq]
  rcases Int.emod_two_eq_zero_or_one (v ⟨0, by omega⟩) with h0 | h0
  · have hall : ∀ i, v i % 2 = 0 := fun i => by rw [hv i ⟨0, by omega⟩, h0]
    have h4 : (∑ i, v i) % 4 = 0 := by rcases h with h | h <;> omega
    have hd : 8 ∣ ∑ i, (v i * v i - 2 * v i) := Finset.dvd_sum (fun i _ => even_mod8 _ (hall i))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hd
    intro hn4
    rw [hn4] at hd
    omega
  · have hall : ∀ i, v i % 2 = 1 := fun i => by rw [hv i ⟨0, by omega⟩, h0]
    have hge : ∑ _i : Fin (2 * n), (1 : Int) ≤ ∑ i, v i * v i := by
      apply Finset.sum_le_sum
      intro i _
      have := hall i
      have hne : v i ≠ 0 := by intro h'; rw [h'] at this; simp at this
      rcases lt_or_gt_of_ne hne with h' | h' <;> nlinarith
    simp at hge
    intro h4
    have : (6 : Int) ≤ 2 * n := by exact_mod_cast (by omega : 6 ≤ 2 * n)
    linarith

lemma spike (m : Nat) (a : Fin m) (t c : Int) :
    (∑ i, (if a = i then t else c)) = m * c + (t - c) := by
  have e : ∀ i, (if a = i then t else c) = c + (if a = i then t - c else 0) := by
    intro i; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma t0 (v : Fin 4 → Int) (h : 0 < 4) : triality4 v ⟨0, h⟩ =
    (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2 := rfl
lemma t1 (v : Fin 4 → Int) (h : 1 < 4) : triality4 v ⟨1, h⟩ =
    (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2 := rfl
lemma t2 (v : Fin 4 → Int) (h : 2 < 4) : triality4 v ⟨2, h⟩ =
    (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ + v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 2 := rfl
lemma t3 (v : Fin 4 → Int) (h : 3 < 4) : triality4 v ⟨3, h⟩ =
    (v ⟨0, by omega⟩ - v ⟨1, by omega⟩ - v ⟨2, by omega⟩ + v ⟨3, by omega⟩) / 2 := rfl

lemma fin4 (P : Fin 4 → Prop) (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) : ∀ i, P i := by
  intro ⟨i, hi⟩
  interval_cases i <;> assumption

lemma sum4 (f : Fin 4 → Int) : ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  rw [Fin.sum_univ_four]; rfl

lemma wl3 (v : Fin 4 → Int) (hv : InWeightLattice 2 v) : InWeightLattice 2 (triality4 v) := by
  have h1 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
  have h2 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
  have h3 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
  show ∀ i j : Fin 4, triality4 v i % 2 = triality4 v j % 2
  apply fin4 <;> apply fin4 <;> simp only [t0, t1, t2, t3] <;> omega

lemma part3 :
    (∀ v : Fin 4 → Int, InWeightLattice 2 v → triality4 (triality4 v) = v) ∧
     (∀ v w : Fin 4 → Int, InWeightLattice 2 v → InWeightLattice 2 w →
        dotInt (triality4 v) (triality4 w) = dotInt v w) ∧
     (∀ v : Fin 4 → Int, InWeightLattice 2 v → InWeightLattice 2 (triality4 v)) ∧
     (∀ v : Fin 4 → Int, InRootLattice 2 v → InRootLattice 2 (triality4 v)) ∧
     (∀ v : Fin 4 → Int, InWeightLattice 2 v → (InSO 2 (by omega) v ↔ InSemiSpinPlus 2 (triality4 v))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h1 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have h2 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have h3 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    funext i
    revert i
    apply fin4 <;> simp only [t0, t1, t2, t3] <;> omega
  · intro v w hv hw
    have h1 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have h2 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have h3 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    have g1 := hw ⟨0, by omega⟩ ⟨1, by omega⟩
    have g2 := hw ⟨0, by omega⟩ ⟨2, by omega⟩
    have g3 := hw ⟨0, by omega⟩ ⟨3, by omega⟩
    unfold dotInt
    rw [sumFin_eq, sumFin_eq]
    show ∑ i : Fin 4, triality4 v i * triality4 w i = ∑ i : Fin 4, v i * w i
    rw [sum4, sum4]
    simp only [t0, t1, t2, t3]
    set a := v ⟨0, by omega⟩
    set b := v ⟨1, by omega⟩
    set c := v ⟨2, by omega⟩
    set d := v ⟨3, by omega⟩
    set a' := w ⟨0, by omega⟩
    set b' := w ⟨1, by omega⟩
    set c' := w ⟨2, by omega⟩
    set d' := w ⟨3, by omega⟩
    have e0 : 2 * ((a + b + c + d) / 2) = a + b + c + d := by omega
    have e1 : 2 * ((a + b - c - d) / 2) = a + b - c - d := by omega
    have e2 : 2 * ((a - b + c - d) / 2) = a - b + c - d := by omega
    have e3 : 2 * ((a - b - c + d) / 2) = a - b - c + d := by omega
    have f0 : 2 * ((a' + b' + c' + d') / 2) = a' + b' + c' + d' := by omega
    have f1 : 2 * ((a' + b' - c' - d') / 2) = a' + b' - c' - d' := by omega
    have f2 : 2 * ((a' - b' + c' - d') / 2) = a' - b' + c' - d' := by omega
    have f3 : 2 * ((a' - b' - c' + d') / 2) = a' - b' - c' + d' := by omega
    generalize (a + b + c + d) / 2 = x0 at e0 ⊢
    generalize (a + b - c - d) / 2 = x1 at e1 ⊢
    generalize (a - b + c - d) / 2 = x2 at e2 ⊢
    generalize (a - b - c + d) / 2 = x3 at e3 ⊢
    generalize (a' + b' + c' + d') / 2 = y0 at f0 ⊢
    generalize (a' + b' - c' - d') / 2 = y1 at f1 ⊢
    generalize (a' - b' + c' - d') / 2 = y2 at f2 ⊢
    generalize (a' - b' - c' + d') / 2 = y3 at f3 ⊢
    have : 4 * (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) = 4 * (a * a' + b * b' + c * c' + d * d') := by
      linear_combination (2 * y0) * e0 + (a + b + c + d) * f0 + (2 * y1) * e1 + (a + b - c - d) * f1
        + (2 * y2) * e2 + (a - b + c - d) * f2 + (2 * y3) * e3 + (a - b - c + d) * f3
    linarith
  · exact wl3
  · intro v ⟨hv, hs⟩
    have h0 := hv ⟨0, by omega⟩
    have h1 := hv ⟨1, by omega⟩
    have h2 := hv ⟨2, by omega⟩
    have h3 := hv ⟨3, by omega⟩
    rw [sumFin_eq] at hs
    unfold InRootLattice
    rw [sumFin_eq]
    change (∑ i : Fin 4, v i) % 4 = 0 at hs
    change (∀ i : Fin 4, triality4 v i % 2 = 0) ∧ (∑ i : Fin 4, triality4 v i) % 4 = 0
    rw [sum4] at hs ⊢
    refine ⟨?_, ?_⟩
    · apply fin4 <;> simp only [t0, t1, t2, t3] <;> omega
    · simp only [t0, t1, t2, t3]; omega
  · intro v hv
    have h1 := hv ⟨0, by omega⟩ ⟨1, by omega⟩
    have h2 := hv ⟨0, by omega⟩ ⟨2, by omega⟩
    have h3 := hv ⟨0, by omega⟩ ⟨3, by omega⟩
    have hsum : (∑ i : Fin 4, triality4 v i) % 4 = 0 ↔ v ⟨0, by omega⟩ % 2 = 0 := by
      rw [sum4]; simp only [t0, t1, t2, t3]
      set a := v ⟨0, by omega⟩
      set b := v ⟨1, by omega⟩
      set c := v ⟨2, by omega⟩
      set d := v ⟨3, by omega⟩
      have e0 : 2 * ((a + b + c + d) / 2) = a + b + c + d := by omega
      have e1 : 2 * ((a + b - c - d) / 2) = a + b - c - d := by omega
      have e2 : 2 * ((a - b + c - d) / 2) = a - b + c - d := by omega
      have e3 : 2 * ((a - b - c + d) / 2) = a - b - c + d := by omega
      generalize (a + b + c + d) / 2 = x0 at e0 ⊢
      generalize (a + b - c - d) / 2 = x1 at e1 ⊢
      generalize (a - b + c - d) / 2 = x2 at e2 ⊢
      generalize (a - b - c + d) / 2 = x3 at e3 ⊢
      have : x0 + x1 + x2 + x3 = 2 * a := by linarith
      rw [this]; omega
    constructor
    · rintro ⟨_, hp⟩
      refine ⟨wl3 v hv, ?_⟩
      exact (phi2_false (n := 2) (triality4 v)).mpr (hsum.mpr ((phi1_false (n := 2) _ v).mp hp))
    · rintro ⟨_, hp⟩
      refine ⟨hv, ?_⟩
      exact (phi1_false (n := 2) _ v).mpr (hsum.mp ((phi2_false (n := 2) (triality4 v)).mp hp))

end OMA.P_mo_193604

open OMA.S_mo_193604 OMA.P_mo_193604 in
/-- Parity/mod-4 bookkeeping of Finset sums for the center map and outer flip, omega on explicit coordinates for D4 triality, and an 8 | x^2 - 2x norm argument for the norm-4 obstruction. -/
theorem OMA.solution : type_of% @OMA.S_mo_193604.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v w hv hw
      have hvw : InWeightLattice n (vecAdd v w) := by
        intro i j; simp only [vecAdd]; have := hv i j; have := hw i j; omega
      refine ⟨hvw, ?_⟩
      have sv := wl_sum_even n (by omega) v hv
      have sw := wl_sum_even n (by omega) w hw
      have hs : (∑ i, vecAdd v w i) = (∑ i, v i) + ∑ i, w i := by
        simp only [vecAdd, Finset.sum_add_distrib]
      simp only [centerMap, z2Add, phi1, phi2, sumFin_eq, hs, vecAdd]
      congr 1
      · rcases Int.emod_two_eq_zero_or_one (v ⟨0, by omega⟩) with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one (w ⟨0, by omega⟩) with h2 | h2 <;>
        · have : (v ⟨0, by omega⟩ + w ⟨0, by omega⟩) % 2 = (v ⟨0, by omega⟩ % 2 + w ⟨0, by omega⟩ % 2) % 2 := by omega
          simp [h1, h2, this]
      · rcases (show (∑ i, v i) % 4 = 0 ∨ (∑ i, v i) % 4 = 2 by omega) with h1 | h1 <;>
        rcases (show (∑ i, w i) % 4 = 0 ∨ (∑ i, w i) % 4 = 2 by omega) with h2 | h2 <;>
        · have : ((∑ i, v i) + ∑ i, w i) % 4 = ((∑ i, v i) % 4 + (∑ i, w i) % 4) % 4 := by omega
          simp [h1, h2, this, Finset.sum_add_distrib] <;> omega
    · intro v hv
      simp only [centerMap, Prod.mk.injEq, phi1_false, phi2_false, InRootLattice, sumFin_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by rw [hv i ⟨0, by omega⟩, h1], h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1 _, h2⟩
    · have z : (⟨0, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := rfl
      have mk : ∀ t c : Int, t % 2 = c % 2 →
          InWeightLattice n (fun i => if (⟨0, by omega⟩ : Fin (2 * n)) = i then t else c) ∧
          centerMap hn (fun i => if (⟨0, by omega⟩ : Fin (2 * n)) = i then t else c) =
            (decide (t % 2 ≠ 0), decide ((((2 * n : Nat) : Int) * c + (t - c)) % 4 ≠ 0)) := by
        intro t c htc
        refine ⟨?_, ?_⟩
        · intro i j; dsimp only; split_ifs <;> omega
        · simp only [centerMap, phi1, phi2, sumFin_eq, spike, ↓reduceIte]
      rintro ⟨c1, c2⟩
      cases c1 <;> cases c2
      · obtain ⟨h1, h2⟩ := mk 0 0 rfl
        exact ⟨_, h1, by rw [h2]; simp⟩
      · obtain ⟨h1, h2⟩ := mk 2 0 rfl
        exact ⟨_, h1, by rw [h2]; simp⟩
      · rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
        · obtain ⟨h1, h2⟩ := mk 1 1 rfl
          refine ⟨_, h1, by rw [h2]; subst hk; push_cast; simp; omega⟩
        · obtain ⟨h1, h2⟩ := mk 3 1 rfl
          refine ⟨_, h1, by rw [h2]; subst hk; push_cast; simp; omega⟩
      · rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
        · obtain ⟨h1, h2⟩ := mk 3 1 rfl
          refine ⟨_, h1, by rw [h2]; subst hk; push_cast; simp; omega⟩
        · obtain ⟨h1, h2⟩ := mk 1 1 rfl
          refine ⟨_, h1, by rw [h2]; subst hk; push_cast; simp; omega⟩
    · intro S h0 hc
      by_cases h1 : S (true, false) <;> by_cases h2 : S (false, true) <;> by_cases h3 : S (true, true)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [*]))))
      · exact absurd (hc _ _ h1 h2) (by simpa [z2Add] using h3)
      · exact absurd (hc _ _ h1 h3) (by simpa [z2Add] using h2)
      · exact Or.inr (Or.inr (Or.inl (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [*])))
      · exact absurd (hc _ _ h2 h3) (by simpa [z2Add] using h1)
      · exact Or.inr (Or.inl (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [*]))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [*]))))
      · exact Or.inl (fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> simp [*])
  · intro n hn
    have hW : ∀ v, InWeightLattice n v ↔ InWeightLattice n (outerFlip v) := by
      intro v
      constructor
      · intro h i j; have := h i j; simp only [outerFlip]; split_ifs <;> omega
      · intro h i j; have := h i j; simp only [outerFlip] at this; split_ifs at this <;> omega
    have hlast : ∀ v : Fin (2 * n) → Int, outerFlip v ⟨2 * n - 1, by omega⟩ = - v ⟨2 * n - 1, by omega⟩ := by
      intro v; simp only [outerFlip]; rw [if_pos (by show 2 * n - 1 + 1 = 2 * n; omega)]
    refine ⟨?_, ?_, hW, ?_, ?_, ?_⟩
    · intro v; funext i; by_cases h : i.val + 1 = 2 * n <;> simp [outerFlip, h]
    · intro v w
      unfold dotInt
      rw [sumFin_eq, sumFin_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [outerFlip]; split_ifs <;> ring
    · intro v
      unfold InRootLattice
      rw [sumFin_eq, sumFin_eq, flip_sum n hn]
      constructor
      · rintro ⟨h1, h2⟩
        have := h1 ⟨2 * n - 1, by omega⟩
        refine ⟨fun i => ?_, by omega⟩
        have := h1 i; simp only [outerFlip]; split_ifs <;> omega
      · rintro ⟨h1, h2⟩
        have hl := h1 ⟨2 * n - 1, by omega⟩
        rw [hlast] at hl
        refine ⟨fun i => ?_, by omega⟩
        have := h1 i; simp only [outerFlip] at this; split_ifs at this <;> omega
    · intro v
      have : phi1 hn (outerFlip v) = phi1 hn v := by simp only [phi1, flip_zero n hn v]
      unfold InSO
      rw [this, hW]
    · intro v
      unfold InSemiSpinPlus InSemiSpinMinus
      rw [← hW]
      constructor
      · rintro ⟨hw, hs⟩
        refine ⟨hw, ?_⟩
        have sv := wl_sum_even n hn v hw
        have hl := hw ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
        rw [phi2_false] at hs
        simp only [phi1, phi2, sumFin_eq, flip_sum n hn, flip_zero n hn v]
        rcases Int.emod_two_eq_zero_or_one (v ⟨0, by omega⟩) with h | h <;> simp [h] <;> omega
      · rintro ⟨hw, hs⟩
        refine ⟨hw, ?_⟩
        have sv := wl_sum_even n hn v hw
        have hl := hw ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
        rw [phi2_false]
        simp only [phi1, phi2, sumFin_eq, flip_sum n hn, flip_zero n hn v] at hs
        rcases Int.emod_two_eq_zero_or_one (v ⟨0, by omega⟩) with h | h <;> simp [h] at hs <;> omega
  · exact part3
  · intro n hn
    set e : Fin (2 * n) → Int := fun i => if (⟨0, by omega⟩ : Fin (2 * n)) = i then 2 else 0
    have heW : InSO n (by omega) e := by
      refine ⟨fun i j => ?_, ?_⟩
      · simp only [e]; split_ifs <;> omega
      · rw [phi1_false]; simp [e]
    have heN : normSq e = 4 := by
      unfold normSq dotInt; rw [sumFin_eq]
      have : ∀ i, e i * e i = if (⟨0, by omega⟩ : Fin (2 * n)) = i then 4 else 0 := by
        intro i; simp only [e]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq]; simp
    have hP : ∀ v, InSemiSpinPlus n v → normSq v ≠ 4 := by
      rintro v ⟨hw, hp⟩
      exact no_norm4 n hn v hw (Or.inr ((phi2_false v).mp hp))
    have hM : ∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4 := by
      rintro v ⟨hw, hp⟩
      apply no_norm4 n hn v hw
      rcases Int.emod_two_eq_zero_or_one (v ⟨0, by omega⟩) with h | h
      · right
        have : phi1 (by omega) v = false := (phi1_false _ v).mpr h
        rw [this] at hp
        exact (phi2_false v).mp hp.symm
      · left; exact h
    refine ⟨⟨e, heW, heN⟩, hP, hM, ?_, ?_⟩
    · rintro ⟨f, hf, hfS⟩
      exact hP _ (hfS e heW) (by rw [hf, heN])
    · rintro ⟨f, hf, hfS⟩
      exact hM _ (hfS e heW) (by rw [hf, heN])

import OMAStatements.S_mo_354074
import Mathlib

namespace OMA.P_mo_354074
open OMA.S_mo_354074

lemma cc_nil : coneContrib [] = 0 := by simp [coneContrib]

lemma cc_cons (m : ℕ) (ms : List ℕ) :
    coneContrib (m :: ms) = (1 - (m : ℚ)⁻¹) + coneContrib ms := by
  simp [coneContrib]

lemma cc_append (a b : List ℕ) : coneContrib (a ++ b) = coneContrib a + coneContrib b := by
  simp [coneContrib, List.map_append, List.sum_append]

lemma inv_weak (m : ℕ) (h : 2 ≤ m) : 0 < (m : ℚ)⁻¹ ∧ (m : ℚ)⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℚ) ≤ m := by exact_mod_cast h
  have hpos : (0 : ℚ) < m := by linarith
  refine ⟨inv_pos.mpr hpos, ?_⟩
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num
  linarith

lemma inv_le_of (m k : ℕ) (hk : 0 < k) (h : k ≤ m) : 0 < (m : ℚ)⁻¹ ∧ (m : ℚ)⁻¹ ≤ 1 / (k : ℚ) := by
  have h2 : (k : ℚ) ≤ m := by exact_mod_cast h
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hpos : (0 : ℚ) < m := by linarith
  refine ⟨inv_pos.mpr hpos, ?_⟩
  rw [one_div]
  exact inv_anti₀ hk' h2

lemma inv_cases (m : ℕ) (h : 2 ≤ m) :
    (m : ℚ)⁻¹ = 1 / 2 ∨ (m : ℚ)⁻¹ = 1 / 3 ∨ (m : ℚ)⁻¹ = 1 / 4 ∨ (m : ℚ)⁻¹ = 1 / 5 ∨
      (m : ℚ)⁻¹ = 1 / 6 ∨ (0 < (m : ℚ)⁻¹ ∧ (m : ℚ)⁻¹ ≤ 1 / 7) := by
  have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ 7 ≤ m := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | hm
  · left; norm_num
  · right; left; norm_num
  · right; right; left; norm_num
  · right; right; right; left; norm_num
  · right; right; right; right; left; norm_num
  · right; right; right; right; right
    have := inv_le_of m 7 (by norm_num) hm
    simpa using this

lemma cc_nonneg (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) : 0 ≤ coneContrib ms := by
  induction ms with
  | nil => simp [cc_nil]
  | cons m ms ih =>
    rw [cc_cons]
    have := inv_weak m (h m (by simp))
    have := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma L3 (x y z : ℚ)
    (hx : x = 1 / 2 ∨ x = 1 / 3 ∨ x = 1 / 4 ∨ x = 1 / 5 ∨ x = 1 / 6 ∨ (0 < x ∧ x ≤ 1 / 7))
    (hy : y = 1 / 2 ∨ y = 1 / 3 ∨ y = 1 / 4 ∨ y = 1 / 5 ∨ y = 1 / 6 ∨ (0 < y ∧ y ≤ 1 / 7))
    (hz : z = 1 / 2 ∨ z = 1 / 3 ∨ z = 1 / 4 ∨ z = 1 / 5 ∨ z = 1 / 6 ∨ (0 < z ∧ z ≤ 1 / 7))
    (hp : 0 < 1 - x - y - z) : 1 / 42 ≤ 1 - x - y - z := by
  rcases hx with hx | hx | hx | hx | hx | ⟨hx, hx'⟩ <;>
  rcases hy with hy | hy | hy | hy | hy | ⟨hy, hy'⟩ <;>
  rcases hz with hz | hz | hz | hz | hz | ⟨hz, hz'⟩ <;>
  linarith

lemma L2 (x y : ℚ)
    (hx : x = 1 / 2 ∨ x = 1 / 3 ∨ x = 1 / 4 ∨ x = 1 / 5 ∨ x = 1 / 6 ∨ (0 < x ∧ x ≤ 1 / 7))
    (hy : y = 1 / 2 ∨ y = 1 / 3 ∨ y = 1 / 4 ∨ y = 1 / 5 ∨ y = 1 / 6 ∨ (0 < y ∧ y ≤ 1 / 7))
    (hp : 0 < 1 - x - y) : 1 / 6 ≤ 1 - x - y := by
  rcases hx with hx | hx | hx | hx | hx | ⟨hx, hx'⟩ <;>
  rcases hy with hy | hy | hy | hy | hy | ⟨hy, hy'⟩ <;>
  linarith

lemma L4 (x y z w : ℚ)
    (hx : x = 1 / 2 ∨ x = 1 / 3 ∨ x = 1 / 4 ∨ x = 1 / 5 ∨ x = 1 / 6 ∨ (0 < x ∧ x ≤ 1 / 7))
    (hy : y = 1 / 2 ∨ y = 1 / 3 ∨ y = 1 / 4 ∨ y = 1 / 5 ∨ y = 1 / 6 ∨ (0 < y ∧ y ≤ 1 / 7))
    (hz : z = 1 / 2 ∨ z = 1 / 3 ∨ z = 1 / 4 ∨ z = 1 / 5 ∨ z = 1 / 6 ∨ (0 < z ∧ z ≤ 1 / 7))
    (hw : w = 1 / 2 ∨ w = 1 / 3 ∨ w = 1 / 4 ∨ w = 1 / 5 ∨ w = 1 / 6 ∨ (0 < w ∧ w ≤ 1 / 7))
    (hp : 0 < 2 - x - y - z - w) : 1 / 6 ≤ 2 - x - y - z - w := by
  have ex : x = 1 / 2 ∨ (0 < x ∧ x ≤ 1 / 3) := by
    rcases hx with hx | hx | hx | hx | hx | ⟨hx, hx'⟩
    · left; exact hx
    all_goals right; constructor <;> linarith
  have ey : y = 1 / 2 ∨ (0 < y ∧ y ≤ 1 / 3) := by
    rcases hy with hx | hx | hx | hx | hx | ⟨hx, hx'⟩
    · left; exact hx
    all_goals right; constructor <;> linarith
  have ez : z = 1 / 2 ∨ (0 < z ∧ z ≤ 1 / 3) := by
    rcases hz with hx | hx | hx | hx | hx | ⟨hx, hx'⟩
    · left; exact hx
    all_goals right; constructor <;> linarith
  have ew : w = 1 / 2 ∨ (0 < w ∧ w ≤ 1 / 3) := by
    rcases hw with hx | hx | hx | hx | hx | ⟨hx, hx'⟩
    · left; exact hx
    all_goals right; constructor <;> linarith
  rcases ex with hx | ⟨hx, hx'⟩ <;> rcases ey with hy | ⟨hy, hy'⟩ <;>
  rcases ez with hz | ⟨hz, hz'⟩ <;> rcases ew with hw | ⟨hw, hw'⟩ <;> linarith

lemma key (a : ℕ) (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < (a : ℚ) - 2 + coneContrib ms) :
    1 / 42 ≤ (a : ℚ) - 2 + coneContrib ms ∧ (1 ≤ a → 1 / 6 ≤ (a : ℚ) - 2 + coneContrib ms) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
  have ha3 : 3 ≤ a → (3 : ℚ) ≤ a := fun h => by exact_mod_cast h
  match ms, h, hp with
  | [], h, hp =>
    rw [cc_nil] at hp ⊢
    rcases ha with rfl | rfl | rfl | h3
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · have := ha3 h3
      constructor
      · linarith
      · intro _; linarith
  | [x], h, hp =>
    rw [cc_cons, cc_nil] at hp ⊢
    have hx := inv_weak x (h x (by simp))
    rcases ha with rfl | rfl | rfl | h3
    · norm_num at hp; linarith
    · norm_num at hp; linarith
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · have := ha3 h3
      constructor
      · linarith
      · intro _; linarith
  | [x, y], h, hp =>
    rw [cc_cons, cc_cons, cc_nil] at hp ⊢
    have hx := inv_weak x (h x (by simp))
    have hy := inv_weak y (h y (by simp))
    have cx := inv_cases x (h x (by simp))
    have cy := inv_cases y (h y (by simp))
    rcases ha with rfl | rfl | rfl | h3
    · norm_num at hp; linarith
    · have := L2 _ _ cx cy (by norm_num at hp; linarith)
      constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · have := ha3 h3
      constructor
      · linarith
      · intro _; linarith
  | [x, y, z], h, hp =>
    rw [cc_cons, cc_cons, cc_cons, cc_nil] at hp ⊢
    have hx := inv_weak x (h x (by simp))
    have hy := inv_weak y (h y (by simp))
    have hz := inv_weak z (h z (by simp))
    have cx := inv_cases x (h x (by simp))
    have cy := inv_cases y (h y (by simp))
    have cz := inv_cases z (h z (by simp))
    rcases ha with rfl | rfl | rfl | h3
    · have := L3 _ _ _ cx cy cz (by norm_num at hp; linarith)
      constructor
      · norm_num; linarith
      · intro h1; omega
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · have := ha3 h3
      constructor
      · linarith
      · intro _; linarith
  | [x, y, z, w], h, hp =>
    rw [cc_cons, cc_cons, cc_cons, cc_cons, cc_nil] at hp ⊢
    have hx := inv_weak x (h x (by simp))
    have hy := inv_weak y (h y (by simp))
    have hz := inv_weak z (h z (by simp))
    have hw := inv_weak w (h w (by simp))
    have cx := inv_cases x (h x (by simp))
    have cy := inv_cases y (h y (by simp))
    have cz := inv_cases z (h z (by simp))
    have cw := inv_cases w (h w (by simp))
    rcases ha with rfl | rfl | rfl | h3
    · have := L4 _ _ _ _ cx cy cz cw (by norm_num at hp; linarith)
      constructor
      · norm_num; linarith
      · intro h1; omega
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · constructor
      · norm_num; linarith
      · intro _; norm_num; linarith
    · have := ha3 h3
      constructor
      · linarith
      · intro _; linarith
  | x :: y :: z :: w :: v :: rest, h, hp =>
    rw [cc_cons, cc_cons, cc_cons, cc_cons, cc_cons] at hp ⊢
    have hx := inv_weak x (h x (by simp))
    have hy := inv_weak y (h y (by simp))
    have hz := inv_weak z (h z (by simp))
    have hw := inv_weak w (h w (by simp))
    have hv := inv_weak v (h v (by simp))
    have hr := cc_nonneg rest (fun m hm => h m (by simp [hm]))
    have h0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    constructor
    · linarith
    · intro _; linarith

lemma rh_pos (g n N g' n' : ℕ) (ms : List ℕ) (hgn : 2 < 2 * g + n)
    (hrh : SatisfiesRH g n N g' n' ms) :
    0 < (N : ℚ) ∧ 0 < ((2 * g' + n' : ℕ) : ℚ) - 2 + coneContrib ms ∧
    ((negEuler g n : ℕ) : ℚ) = (N : ℚ) * (((2 * g' + n' : ℕ) : ℚ) - 2 + coneContrib ms) ∧
    negOrbEuler g' n' ms = ((2 * g' + n' : ℕ) : ℚ) - 2 + coneContrib ms := by
  unfold SatisfiesRH at hrh
  have e : negOrbEuler g' n' ms = ((2 * g' + n' : ℕ) : ℚ) - 2 + coneContrib ms := by
    unfold negOrbEuler; push_cast; ring
  rw [e] at hrh
  have hE : ((negEuler g n : ℕ) : ℚ) = (2 * g + n : ℚ) - 2 := by
    unfold negEuler
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hEpos : (0 : ℚ) < (2 * g + n : ℚ) - 2 := by
    have : ((2 : ℕ) : ℚ) < ((2 * g + n : ℕ) : ℚ) := by exact_mod_cast hgn
    push_cast at this; linarith
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hprod : 0 < (N : ℚ) * (((2 * g' + n' : ℕ) : ℚ) - 2 + coneContrib ms) := by
    rw [← hrh]; exact hEpos
  have hNpos : 0 < (N : ℚ) := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hprod; simp at hprod
  refine ⟨hNpos, ?_, ?_, e⟩
  · exact (mul_pos_iff_of_pos_left hNpos).mp hprod
  · rw [hE, hrh]

lemma bound (g n N g' n' : ℕ) (ms : List ℕ) (hgn : 2 < 2 * g + n)
    (hms : ∀ m ∈ ms, 2 ≤ m) (hrh : SatisfiesRH g n N g' n' ms) :
    ((1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n) ∧
    (1 ≤ n' → (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms ∧ N ≤ 6 * negEuler g n) := by
  obtain ⟨hN, hX, hE, e⟩ := rh_pos g n N g' n' ms hgn hrh
  obtain ⟨k1, k2⟩ := key (2 * g' + n') ms hms hX
  rw [e]
  refine ⟨⟨k1, ?_⟩, fun h1 => ⟨k2 (by omega), ?_⟩⟩
  · have : (N : ℚ) ≤ 42 * ((negEuler g n : ℕ) : ℚ) := by
      rw [hE]; nlinarith
    exact_mod_cast this
  · have k2' := k2 (by omega)
    have : (N : ℚ) ≤ 6 * ((negEuler g n : ℕ) : ℚ) := by
      rw [hE]; nlinarith
    exact_mod_cast this

lemma punct (N : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) :
    (N : ℚ) * coneContrib ds = (N : ℚ) * (ds.length : ℚ) - (((ds.map (fun d => N / d)).sum : ℕ) : ℚ) := by
  induction ds with
  | nil => simp [cc_nil]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    rw [cc_cons, mul_add, ih']
    have hd0 : (d : ℚ) ≠ 0 := by
      have : 0 < d := hd.1
      positivity
    have : ((N / d : ℕ) : ℚ) = (N : ℚ) * (d : ℚ)⁻¹ := by
      rw [Nat.cast_div hd.2 hd0, div_eq_mul_inv]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [this]
    ring

end OMA.P_mo_354074

open OMA.S_mo_354074 OMA.P_mo_354074 in
/-- Hurwitz bound by case analysis on the cone orders: a positive orbifold Euler characteristic is at least 1/42 (1/6 with a puncture); the puncture-orbit part is a cast computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_354074.main := by
  refine ⟨?_, ?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro g n N g' n' ms hgn hms hrh
    exact (bound g n N g' n' ms hgn hms hrh).1
  · intro g n N g' n' ms hn' hgn hms hrh
    exact (bound g n N g' n' ms hgn hms hrh).2 hn'
  · simp only [negOrbEuler, cc_cons, cc_nil]; norm_num
  · simp only [SatisfiesRH, negOrbEuler, cc_cons, cc_nil]; norm_num
  · simp only [negOrbEuler, cc_cons, cc_nil]; norm_num
  · simp only [SatisfiesRH, negOrbEuler, cc_cons, cc_nil]; norm_num
  · simp only [SatisfiesRH, negOrbEuler, cc_cons, cc_nil]; norm_num
  · intro g n N N_ext g' n' ms hgn hms hrh hext
    have := (bound g n N g' n' ms hgn hms hrh).1.2
    omega
  · norm_num [negEuler]
  · intro g N g' ms ds hds
    have hp := punct N ds hds
    unfold SatisfiesRH negOrbEuler
    rw [cc_append]
    generalize (ds.map (fun d => N / d)).sum = S at hp ⊢
    constructor
    · intro h
      push_cast at h ⊢
      linarith
    · intro h
      push_cast at h ⊢
      linarith

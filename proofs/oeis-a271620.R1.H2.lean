import OMAReductions.R_oeis_a271620_R1
import Mathlib

open OMA.S_oeis_a271620

namespace OMA.SharingNimB

/-- Even 2-adic valuation (true for `0`). -/
def Ev (d : ℕ) : Prop := Even (padicValNat 2 d)

theorem ev_zero : Ev 0 := by simp [Ev]

theorem ev_odd {d : ℕ} (h : d % 2 = 1) : Ev d := by
  unfold Ev
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨0, rfl⟩

theorem ev_two_mul {d : ℕ} (h : d ≠ 0) : Ev (2 * d) ↔ ¬ Ev d := by
  unfold Ev
  rw [padicValNat.mul (by norm_num) h, padicValNat_self, add_comm, Nat.even_add_one]

theorem ev_half {d : ℕ} (h : ¬ Ev d) : d % 2 = 0 ∧ d ≠ 0 ∧ Ev (d / 2) := by
  have h0 : d ≠ 0 := fun h0 => h (h0 ▸ ev_zero)
  have h2 : d % 2 = 0 := by
    by_contra h2
    exact h (ev_odd (by omega))
  refine ⟨h2, h0, ?_⟩
  by_contra h3
  have h4 : d = 2 * (d / 2) := by omega
  have := (ev_two_mul (d := d / 2) (by omega)).mpr h3
  rw [← h4] at this
  exact h this

/-- A move on explicit triples. -/
def Mv (a b c a' b' c' : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ((b + 2 * k ≤ a ∧ a' + k = a ∧ b' = b + k ∧ c' = c) ∨
     (c + 2 * k ≤ a ∧ a' + k = a ∧ c' = c + k ∧ b' = b) ∨
     (a + 2 * k ≤ b ∧ b' + k = b ∧ a' = a + k ∧ c' = c) ∨
     (c + 2 * k ≤ b ∧ b' + k = b ∧ c' = c + k ∧ a' = a) ∨
     (a + 2 * k ≤ c ∧ c' + k = c ∧ a' = a + k ∧ b' = b) ∨
     (b + 2 * k ≤ c ∧ c' + k = c ∧ b' = b + k ∧ a' = a))

/-- The zero positions: two equal piles, the third at a distance of even 2-adic valuation. -/
def Z (a b c : ℕ) : Prop :=
  ∃ d : ℕ, Ev d ∧
    ((a = b ∧ (c = a + d ∨ a = c + d)) ∨
     (a = c ∧ (b = a + d ∨ a = b + d)) ∨
     (b = c ∧ (a = b + d ∨ b = a + d)))

theorem mv_of_move {p q : Position} (h : IsMove p q) :
    Mv (p 0) (p 1) (p 2) (q 0) (q 1) (q 2) := by
  obtain ⟨i, j, hij, k, hk, hb, hi, hj, hr⟩ := h
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  refine ⟨k, hk, ?_⟩
  clear hr
  fin_cases i <;> fin_cases j <;>
    simp only [ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false, Fin.isValue,
      Fin.reduceEq, not_false_eq_true, forall_const, IsEmpty.forall_iff] at hij h0 h1 h2 hb hi hj
  all_goals (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))

theorem move_of_mv {p : Position} {a' b' c' : ℕ}
    (h : Mv (p 0) (p 1) (p 2) a' b' c') : IsMove p ![a', b', c'] := by
  obtain ⟨k, hk, h⟩ := h
  rcases h with h | h | h | h | h | h
  · refine ⟨0, 1, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega
  · refine ⟨0, 2, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega
  · refine ⟨1, 0, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega
  · refine ⟨1, 2, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega
  · refine ⟨2, 0, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega
  · refine ⟨2, 1, by decide, k, hk, by omega, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro l; fin_cases l <;> simp <;> omega

theorem aux (x y k : ℕ) (hk : 0 < k) (h : y + k ≤ x) :
    x ^ 2 + (y + k) ^ 2 < (x + k) ^ 2 + y ^ 2 := by
  nlinarith [Nat.mul_pos hk hk, Nat.mul_le_mul_left k h]

theorem en_lt {a b c a' b' c' : ℕ} (h : Mv a b c a' b' c') :
    a' ^ 2 + b' ^ 2 + c' ^ 2 < a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨k, hk, h⟩ := h
  rcases h with ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ |
      ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ <;> subst h1 h2 h3
  · linarith [aux a' b k hk (by omega)]
  · linarith [aux a' c k hk (by omega)]
  · linarith [aux b' a k hk (by omega)]
  · linarith [aux b' c k hk (by omega)]
  · linarith [aux c' a k hk (by omega)]
  · linarith [aux c' b k hk (by omega)]

theorem Z_s12 {a b c : ℕ} : Z a b c → Z b a c := by
  rintro ⟨d, hd, h⟩; refine ⟨d, hd, ?_⟩; rcases h with h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))

theorem Z_s23 {a b c : ℕ} : Z a b c → Z a c b := by
  rintro ⟨d, hd, h⟩; refine ⟨d, hd, ?_⟩; rcases h with h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))

theorem Mv_s12 {a b c a' b' c' : ℕ} : Mv a b c a' b' c' → Mv b a c b' a' c' := by
  rintro ⟨k, hk, h⟩; refine ⟨k, hk, ?_⟩; rcases h with h | h | h | h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))

theorem Mv_s23 {a b c a' b' c' : ℕ} : Mv a b c a' b' c' → Mv a c b a' c' b' := by
  rintro ⟨k, hk, h⟩; refine ⟨k, hk, ?_⟩; rcases h with h | h | h | h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))

theorem wlog_sorted (P : ℕ → ℕ → ℕ → Prop) (h12 : ∀ a b c, P a b c → P b a c)
    (h23 : ∀ a b c, P a b c → P a c b) (hs : ∀ a b c, a ≤ b → b ≤ c → P a b c) :
    ∀ a b c, P a b c := by
  intro a b c
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact hs a b c h1 h2
  · exact hs a b c h1 h2
  · exact h23 _ _ _ (hs a c b h3 h2)
  · exact h23 _ _ _ (h12 _ _ _ (hs c a b h3 h1))
  · exact h12 _ _ _ (hs b a c h1 h3)
  · exact h12 _ _ _ (h23 _ _ _ (hs b c a h2 h3))
  · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs c b a h2 h1)))
  · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs c b a h2 h1)))

/-- No move joins two zero positions. -/
theorem no_ZZ {a b c a' b' c' : ℕ} (hz : Z a b c) (hm : Mv a b c a' b' c') : ¬ Z a' b' c' := by
  obtain ⟨d, hd, h⟩ := hz
  obtain ⟨k, hk, hm⟩ := hm
  rintro ⟨d', hd', h'⟩
  have key : d = 2 * d' ∧ d' ≠ 0 := by omega
  rw [key.1] at hd
  exact (ev_two_mul key.2).mp hd hd'

theorem to_Z_sorted (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hz : ¬ Z a b c) :
    ∃ a' b' c', Mv a b c a' b' c' ∧ Z a' b' c' := by
  by_cases h1 : a = b
  · have hn : ¬ Ev (c - a) := fun h => hz ⟨c - a, h, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩
    obtain ⟨e1, e2, e3⟩ := ev_half hn
    exact ⟨a, b + (c - a) / 2, c - (c - a) / 2, ⟨(c - a) / 2, by omega, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩,
      ⟨(c - a) / 2, e3, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩⟩
  by_cases h2 : b = c
  · have hn : ¬ Ev (b - a) := fun h => hz ⟨b - a, h, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩
    obtain ⟨e1, e2, e3⟩ := ev_half hn
    exact ⟨a + (b - a) / 2, b - (b - a) / 2, c, ⟨(b - a) / 2, by omega, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩,
      ⟨(b - a) / 2, e3, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩⟩
  by_cases h3 : Ev ((a + c - 2 * b) + (2 * b - (a + c)))
  · by_cases h4 : b - a ≤ c - b
    · exact ⟨a + (b - a), b, c - (b - a), ⟨b - a, by omega, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩, ⟨_, h3, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩⟩
    · exact ⟨a + (c - b), b, c - (c - b), ⟨c - b, by omega, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩, ⟨_, h3, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩⟩
  · obtain ⟨e1, e2, e3⟩ := ev_half h3
    exact ⟨a + (c - a) / 2, b, c - (c - a) / 2, ⟨(c - a) / 2, by omega, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩,
      ⟨_, e3, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩⟩

/-- Every non-zero position has a move to a zero position. -/
theorem to_Z : ∀ a b c : ℕ, ¬ Z a b c → ∃ a' b' c', Mv a b c a' b' c' ∧ Z a' b' c' := by
  apply wlog_sorted
  · intro a b c h hz
    obtain ⟨a', b', c', hm, hz'⟩ := h (fun h' => hz (Z_s12 h'))
    exact ⟨b', a', c', Mv_s12 hm, Z_s12 hz'⟩
  · intro a b c h hz
    obtain ⟨a', b', c', hm, hz'⟩ := h (fun h' => hz (Z_s23 h'))
    exact ⟨a', c', b', Mv_s23 hm, Z_s23 hz'⟩
  · exact to_Z_sorted

def en (p : Position) : ℕ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

theorem zero_of_Z (g : Position → ℕ) (hg : IsGrundy g) :
    ∀ n : ℕ, ∀ p : Position, en p = n → Z (p 0) (p 1) (p 2) → g p = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hz
    have h0 : (0 : ℕ) ∈ {m : ℕ | ∀ q : Position, IsMove p q → g q ≠ m} := by
      show ∀ q : Position, IsMove p q → g q ≠ 0
      intro q hq
      have hmq := mv_of_move hq
      have hnz := no_ZZ hz hmq
      obtain ⟨a', b', c', hm, hz'⟩ := to_Z _ _ _ hnz
      have hr := move_of_mv hm
      have e1 := en_lt hmq
      have e2 := en_lt hm
      have hgr : g ![a', b', c'] = 0 :=
        ih (en ![a', b', c']) (by
          have : en ![a', b', c'] = a' ^ 2 + b' ^ 2 + c' ^ 2 := rfl
          have : en p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := rfl
          omega) _ rfl hz'
      have hne : g ![a', b', c'] ≠ g q := (hg q).1 _ hr
      rw [hgr] at hne
      exact fun h => hne h.symm
    exact Nat.le_zero.mp ((hg p).2 h0)

theorem ev_mod4 {d : ℕ} (h : Ev d) : d % 4 ≠ 2 := by
  intro h2
  have h4 : d = 2 * (d / 2) := by omega
  have ho : Ev (d / 2) := ev_odd (by omega)
  rw [h4] at h
  exact (ev_two_mul (by omega)).mp h ho

theorem ev_8 {d : ℕ} (h : ¬ Ev d) (h2 : d % 4 ≠ 2) : d % 8 = 0 ∧ d ≠ 0 := by
  obtain ⟨e1, e2, e3⟩ := ev_half h
  have := ev_mod4 e3
  omega

/-- The one positions. -/
def O (a b c : ℕ) : Prop :=
  (a = b ∧ (c + 2) % 4 = a % 4) ∨
  (a = c ∧ (b + 2) % 4 = a % 4) ∨
  (b = c ∧ (a + 2) % 4 = b % 4) ∨
  (b = a + 2 ∧ c % 4 = (a + 1) % 4) ∨
  (a = b + 2 ∧ c % 4 = (b + 1) % 4) ∨
  (c = a + 2 ∧ b % 4 = (a + 1) % 4) ∨
  (a = c + 2 ∧ b % 4 = (c + 1) % 4) ∨
  (c = b + 2 ∧ a % 4 = (b + 1) % 4) ∨
  (b = c + 2 ∧ a % 4 = (c + 1) % 4)

theorem O_s12 {a b c : ℕ} : O a b c → O b a c := by
  intro h; rcases h with h | h | h | h | h | h | h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))

theorem O_s23 {a b c : ℕ} : O a b c → O a c b := by
  intro h; rcases h with h | h | h | h | h | h | h | h | h <;> (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))

theorem O_not_Z {a b c : ℕ} (ho : O a b c) : ¬ Z a b c := by
  rintro ⟨d, hd, hz⟩
  have := ev_mod4 hd
  rcases ho with h | h | h | h | h | h | h | h | h <;> omega

/-- No move joins two one positions. -/
theorem no_OO {a b c a' b' c' : ℕ} (ho : O a b c) (hm : Mv a b c a' b' c') : ¬ O a' b' c' := by
  obtain ⟨k, hk, hm⟩ := hm
  intro ho'
  unfold O at ho'
  rcases ho with h | h | h | h | h | h | h | h | h <;> rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> omega

set_option maxHeartbeats 1000000 in
theorem to_O_lo (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (n4 : ¬ (b = a + 2 ∧ c % 4 = (a + 1) % 4)) (n6 : ¬ (c = a + 2 ∧ b % 4 = (a + 1) % 4))
    (n8 : ¬ (c = b + 2 ∧ a % 4 = (b + 1) % 4)) (hfe : b - a ≤ c - b) :
    ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := by
  have CA : ∀ k, 0 < k → a + 2 * k ≤ c → O (a + k) b (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))))⟩, h'⟩
  have CB : ∀ k, 0 < k → b + 2 * k ≤ c → O a (b + k) (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a, b + k, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, by omega, rfl, rfl⟩)))))⟩, h'⟩
  have BA : ∀ k, 0 < k → a + 2 * k ≤ b → O (a + k) (b - k) c →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b - k, c, ⟨k, hk, Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))⟩, h'⟩
  by_cases c1 : c - b = b - a
  · exact CA (b - a - 1) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c2 : (c - b - (b - a)) % 4 = 2
  · exact CA (b - a) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c3 : (c - b - (b - a)) % 8 = 4
  · exact CA ((c - a) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c4 : (c - b - (b - a)) % 8 = 0
  · exact CA ((c - a - 2) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c5 : (c - b - (b - a)) % 4 = 1
  · by_cases c51 : 3 ≤ b - a
    · exact CA (b - a - 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
    by_cases c52 : (c - b) % 8 = 2
    · exact CB ((c - b) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
    · exact CB ((c - b - 2) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c6 : c - b - (b - a) = 3
  · exact CA (b - a + 1) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  · exact CA (b - a + 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))

set_option maxHeartbeats 1000000 in
theorem to_O_hi (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (n4 : ¬ (b = a + 2 ∧ c % 4 = (a + 1) % 4)) (n6 : ¬ (c = a + 2 ∧ b % 4 = (a + 1) % 4))
    (n8 : ¬ (c = b + 2 ∧ a % 4 = (b + 1) % 4)) (hfe : ¬ b - a ≤ c - b) :
    ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := by
  have CA : ∀ k, 0 < k → a + 2 * k ≤ c → O (a + k) b (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))))⟩, h'⟩
  have CB : ∀ k, 0 < k → b + 2 * k ≤ c → O a (b + k) (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a, b + k, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, by omega, rfl, rfl⟩)))))⟩, h'⟩
  have BA : ∀ k, 0 < k → a + 2 * k ≤ b → O (a + k) (b - k) c →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b - k, c, ⟨k, hk, Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))⟩, h'⟩
  by_cases c2 : (b - a - (c - b)) % 4 = 2
  · exact CA (c - b) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c3 : (b - a - (c - b)) % 8 = 4
  · exact CA ((c - a) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c4 : (b - a - (c - b)) % 8 = 0
  · exact CA ((c - a - 2) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases c5 : (b - a - (c - b)) % 4 = 1
  · by_cases c51 : 3 ≤ c - b
    · exact CA (c - b - 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
    by_cases c52 : (b - a) % 8 = 2
    · exact BA ((b - a) / 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
    · obtain ⟨t, ht⟩ : ∃ t, b - a = 8 * t + 6 := ⟨(b - a) / 8, by omega⟩
      have hc : c = b + 1 := by omega
      have hb : b = a + 8 * t + 6 := by omega
      subst hc hb
      exact BA (4 * t + 2) (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  by_cases c6 : b - a - (c - b) = 3
  · exact CA (c - b + 1) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  · exact CA (c - b + 2) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))

theorem to_O_sorted (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hz : ¬ Z a b c) (ho : ¬ O a b c) :
    ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := by
  have CA : ∀ k, 0 < k → a + 2 * k ≤ c → O (a + k) b (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))))⟩, h'⟩
  have CB : ∀ k, 0 < k → b + 2 * k ≤ c → O a (b + k) (c - k) →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a, b + k, c - k, ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, by omega, rfl, rfl⟩)))))⟩, h'⟩
  have BA : ∀ k, 0 < k → a + 2 * k ≤ b → O (a + k) (b - k) c →
      ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := fun k hk h h' =>
    ⟨a + k, b - k, c, ⟨k, hk, Or.inr (Or.inr (Or.inl ⟨h, by omega, rfl, rfl⟩))⟩, h'⟩
  by_cases h1 : a = b
  · have hn : ¬ Ev (c - a) := fun h => hz ⟨c - a, h, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩
    have hm : (c - a) % 4 ≠ 2 := fun h => ho (Or.inl ⟨h1, by omega⟩)
    obtain ⟨e1, e2⟩ := ev_8 hn hm
    exact CA ((c - a) / 2 - 1) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  by_cases h2 : b = c
  · have hn : ¬ Ev (b - a) := fun h => hz ⟨b - a, h, by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr ((by omega))))⟩
    have hm : (b - a) % 4 ≠ 2 := fun h => ho (Or.inr (Or.inr (Or.inl ⟨h2, by omega⟩)))
    obtain ⟨e1, e2⟩ := ev_8 hn hm
    exact BA ((b - a) / 2 - 1) (by omega) (by omega) (by (first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
  have n4 : ¬ (b = a + 2 ∧ c % 4 = (a + 1) % 4) := fun h => ho (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have n6 : ¬ (c = a + 2 ∧ b % 4 = (a + 1) % 4) := fun h => ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have n8 : ¬ (c = b + 2 ∧ a % 4 = (b + 1) % 4) := fun h => ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  by_cases hfe : b - a ≤ c - b
  · exact to_O_lo a b c (by omega) (by omega) n4 n6 n8 hfe
  · exact to_O_hi a b c (by omega) (by omega) n4 n6 n8 hfe

/-- Every position that is neither zero nor one has a move to a one position. -/
theorem to_O : ∀ a b c : ℕ, ¬ Z a b c → ¬ O a b c → ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c' := by
  refine wlog_sorted
    (fun a b c => ¬ Z a b c → ¬ O a b c → ∃ a' b' c', Mv a b c a' b' c' ∧ O a' b' c') ?_ ?_ ?_
  · intro a b c h hz ho
    obtain ⟨a', b', c', hm, ho'⟩ := h (fun h' => hz (Z_s12 h')) (fun h' => ho (O_s12 h'))
    exact ⟨b', a', c', Mv_s12 hm, O_s12 ho'⟩
  · intro a b c h hz ho
    obtain ⟨a', b', c', hm, ho'⟩ := h (fun h' => hz (Z_s23 h')) (fun h' => ho (O_s23 h'))
    exact ⟨a', c', b', Mv_s23 hm, O_s23 ho'⟩
  · exact to_O_sorted

theorem one_of_O (g : Position → ℕ) (hg : IsGrundy g) :
    ∀ n : ℕ, ∀ p : Position, en p = n → O (p 0) (p 1) (p 2) → g p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp ho
    have hnz := O_not_Z ho
    obtain ⟨a', b', c', hm, hz'⟩ := to_Z _ _ _ hnz
    have hg0 : g ![a', b', c'] = 0 := zero_of_Z g hg _ _ rfl hz'
    have hne0 : g p ≠ 0 := by
      have hne : g ![a', b', c'] ≠ g p := (hg p).1 _ (move_of_mv hm)
      rw [hg0] at hne
      exact fun h => hne h.symm
    have h1 : (1 : ℕ) ∈ {m : ℕ | ∀ q : Position, IsMove p q → g q ≠ m} := by
      show ∀ q : Position, IsMove p q → g q ≠ 1
      intro q hq
      have hmq := mv_of_move hq
      by_cases hzq : Z (q 0) (q 1) (q 2)
      · rw [zero_of_Z g hg _ _ rfl hzq]
        exact Nat.zero_ne_one
      · have hnq := no_OO ho hmq
        obtain ⟨a2, b2, c2, hm2, ho2⟩ := to_O _ _ _ hzq hnq
        have hr := move_of_mv hm2
        have e1 := en_lt hmq
        have e2 := en_lt hm2
        have hgr : g ![a2, b2, c2] = 1 :=
          ih (en ![a2, b2, c2]) (by
            have : en ![a2, b2, c2] = a2 ^ 2 + b2 ^ 2 + c2 ^ 2 := rfl
            have : en p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := rfl
            omega) _ rfl ho2
        have hne : g ![a2, b2, c2] ≠ g q := (hg q).1 _ hr
        rw [hgr] at hne
        exact fun h => hne h.symm
    have := (hg p).2 h1
    omega

end OMA.SharingNimB

theorem OMA.solution : OMA.R_oeis_a271620_R1.H2 := by
  intro g hg j
  refine OMA.SharingNimB.one_of_O g hg _ _ rfl (Or.inl ⟨rfl, ?_⟩)
  show (4 * j + 2 + 2) % 4 = 0 % 4
  omega

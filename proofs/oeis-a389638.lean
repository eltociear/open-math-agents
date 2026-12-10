import OMAStatements.S_oeis_a389638
import Mathlib

namespace OMA.Pre389638
open OMA.S_oeis_a389638

def P8 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

theorem prime_small (p : ℕ) (hp : p.Prime) (h : p ≤ 19) : p ∈ P8 := by
  interval_cases p <;> first | decide | exact absurd hp (by norm_num)

theorem fwd : ∀ p ∈ P8, ∀ q ∈ P8, ∀ r ∈ P8, ∀ s ∈ P8,
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) % 2 = 0 → (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 ≤ 198 →
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 ∈ terms := by
  decide +kernel

def table : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 2, 2, 2, 2), (13, 2, 2, 3, 3), (18, 3, 3, 3, 3), (21, 2, 2, 3, 5), (26, 3, 3, 3, 5), (29, 2, 2, 5, 5), (33, 2, 2, 3, 7), (34, 3, 3, 5, 5), (38, 3, 3, 3, 7), (41, 2, 2, 5, 7), (42, 3, 5, 5, 5), (46, 3, 3, 5, 7), (50, 5, 5, 5, 5), (53, 2, 2, 7, 7), (54, 3, 5, 5, 7), (58, 3, 3, 7, 7), (62, 5, 5, 5, 7), (66, 3, 5, 7, 7), (69, 2, 2, 3, 11), (74, 3, 3, 3, 11), (77, 2, 2, 5, 11), (78, 3, 7, 7, 7), (82, 3, 3, 5, 11), (86, 5, 7, 7, 7), (89, 2, 2, 7, 11), (90, 3, 5, 5, 11), (93, 2, 2, 3, 13), (94, 3, 3, 7, 11), (98, 3, 3, 3, 13), (101, 2, 2, 5, 13), (102, 3, 5, 7, 11), (106, 3, 3, 5, 13), (110, 5, 5, 7, 11), (113, 2, 2, 7, 13), (114, 3, 5, 5, 13), (118, 3, 3, 7, 13), (122, 5, 5, 5, 13), (125, 2, 2, 11, 11), (126, 3, 5, 7, 13), (130, 3, 3, 11, 11), (134, 5, 5, 7, 13), (138, 3, 5, 11, 11), (146, 5, 5, 11, 11), (149, 2, 2, 11, 13), (150, 3, 7, 11, 11), (153, 2, 2, 3, 17), (154, 3, 3, 11, 13), (158, 3, 3, 3, 17), (161, 2, 2, 5, 17), (162, 3, 5, 11, 13), (166, 3, 3, 5, 17), (170, 5, 5, 11, 13), (173, 2, 2, 7, 17), (174, 3, 5, 5, 17), (178, 3, 3, 7, 17), (182, 5, 5, 5, 17), (186, 3, 5, 7, 17), (189, 2, 2, 3, 19), (194, 3, 3, 3, 19), (197, 2, 2, 5, 19), (198, 3, 7, 7, 17)]

theorem table_ok : ∀ e ∈ table, e.2.1 ∈ P8 ∧ e.2.2.1 ∈ P8 ∧ e.2.2.2.1 ∈ P8 ∧ e.2.2.2.2 ∈ P8 ∧
    2 * e.1 = e.2.1 ^ 2 + e.2.2.1 ^ 2 + e.2.2.2.1 ^ 2 + e.2.2.2.2 ^ 2 := by
  decide +kernel

theorem table_all : ∀ k ∈ terms, ∃ e ∈ table, e.1 = k := by
  decide +kernel

theorem P8_prime : ∀ p ∈ P8, p.Prime := by
  intro p hp
  simp only [P8, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.Pre389638

open OMA.S_oeis_a389638 OMA.Pre389638 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  constructor
  · rintro ⟨p, q, r, s, hp, hq, hr, hs, h⟩
    have bound : ∀ x : ℕ, x ^ 2 ≤ 396 → x ≤ 19 := by
      intro x hx
      by_contra hc
      have : 20 ≤ x := by omega
      nlinarith
    have hp' := prime_small p hp (bound p (by nlinarith [hk.2]))
    have hq' := prime_small q hq (bound q (by nlinarith [hk.2]))
    have hr' := prime_small r hr (bound r (by nlinarith [hk.2]))
    have hs' := prime_small s hs (bound s (by nlinarith [hk.2]))
    have h1 := fwd p hp' q hq' r hr' s hs' (by omega) (by omega)
    have h2 : (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 = k := by omega
    rw [h2] at h1
    exact h1
  · intro hmem
    obtain ⟨e, he, rfl⟩ := table_all k hmem
    obtain ⟨h1, h2, h3, h4, h5⟩ := table_ok e he
    exact ⟨_, _, _, _, P8_prime _ h1, P8_prime _ h2, P8_prime _ h3, P8_prime _ h4, h5⟩

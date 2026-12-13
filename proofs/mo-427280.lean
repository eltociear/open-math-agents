import OMAStatements.S_mo_427280
import Mathlib

namespace OMA.P_mo_427280

theorem ceil_bounds (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
    (⌈(n : ℚ) / (d : ℚ)⌉ - 1) * (d : ℤ) < n ∧ n ≤ ⌈(n : ℚ) / (d : ℚ)⌉ * (d : ℤ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  constructor
  · have h : ((⌈(n : ℚ) / (d : ℚ)⌉ - 1 : ℤ) : ℚ) < (n : ℚ) / (d : ℚ) := Int.lt_ceil.1 (by omega)
    rw [lt_div_iff₀ hdq] at h
    exact_mod_cast h
  · have h : (n : ℚ) / (d : ℚ) ≤ (⌈(n : ℚ) / (d : ℚ)⌉ : ℚ) := Int.le_ceil _
    rw [div_le_iff₀ hdq] at h
    exact_mod_cast h

theorem ceil_of_bounds (d : ℕ) (n c : ℤ) (hd : 1 ≤ d) (h1 : (c - 1) * (d : ℤ) < n)
    (h2 : n ≤ c * (d : ℤ)) : ⌈(n : ℚ) / (d : ℚ)⌉ = c := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hdq]; exact_mod_cast h1
  · rw [div_le_iff₀ hdq]; exact_mod_cast h2

theorem ceil_succ (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
    ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ =
      ⌈(n : ℚ) / (d : ℚ)⌉ + if (d : ℤ) ∣ n then 1 else 0 := by
  obtain ⟨h1, h2⟩ := ceil_bounds d n hd
  have hdz : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  by_cases hdiv : (d : ℤ) ∣ n
  · rw [if_pos hdiv]
    obtain ⟨k, rfl⟩ := hdiv
    have hk1 : ⌈(((d : ℤ) * k : ℤ) : ℚ) / (d : ℚ)⌉ - 1 < k := by
      apply lt_of_mul_lt_mul_right (a := (d : ℤ)) _ (by omega)
      linarith
    have hk2 : k ≤ ⌈(((d : ℤ) * k : ℤ) : ℚ) / (d : ℚ)⌉ := by
      apply le_of_mul_le_mul_right (a := (d : ℤ)) _ (by omega)
      linarith
    have hk : ⌈(((d : ℤ) * k : ℤ) : ℚ) / (d : ℚ)⌉ = k := by omega
    rw [hk]
    apply ceil_of_bounds d _ _ hd <;> linarith
  · rw [if_neg hdiv, add_zero]
    have hlt : n < ⌈(n : ℚ) / (d : ℚ)⌉ * (d : ℤ) :=
      lt_of_le_of_ne h2 (fun h => hdiv (Dvd.intro_left _ h.symm))
    apply ceil_of_bounds d _ _ hd <;> linarith

end OMA.P_mo_427280

open OMA.P_mo_427280 in
/-- From the integer bounds (c-1)d < n ≤ cd characterising c = ⌈n/d⌉ one gets ⌈(n+1)/d⌉ = ⌈n/d⌉ + [d ∣ n]; the four claims follow by case split, induction, and shifting by multiples of d. -/
theorem OMA.solution : type_of% @OMA.S_mo_427280.main := by
  intro dimFix
  have hdf : ∀ (d : ℕ) (n : ℤ), dimFix d n = if (d : ℤ) ∣ n then 2 else 0 := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n hd
    rw [ceil_succ d n hd, hdf]
    split_ifs <;> ring
  · intro d n hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hdf]
      have e : (((n + 1 : ℕ)) : ℚ) = (((n : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      have e' : ((n : ℕ) : ℚ) = (((n : ℤ)) : ℚ) := by push_cast; rfl
      rw [e, e', ceil_succ d (n : ℤ) hd]
      split_ifs <;> ring
  · intro d n hd hnd h
    rw [ceil_succ d n (by omega), if_neg hnd] at h
    omega
  · intro d m k n hd hdm
    obtain ⟨q, rfl⟩ := hdm
    obtain ⟨h1, h2⟩ := ceil_bounds d n hd
    have hdz : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have key := ceil_of_bounds d (n + k * ((d * q : ℕ) : ℤ)) (⌈(n : ℚ) / (d : ℚ)⌉ + k * (q : ℤ)) hd
      (by push_cast; linarith) (by push_cast; linarith)
    rw [key, Nat.mul_div_cancel_left q (by omega)]
    ring

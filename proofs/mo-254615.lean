import OMAStatements.S_mo_254615
import Mathlib

/-- Both filtered boxes are exactly the natural and integer divisor antidiagonals, whose cardinalities are d(n) and 2 d(n). -/
theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hA : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  constructor
  · rw [← hA]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, hn.ne'⟩
    · rintro ⟨h, _⟩
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h
        omega
      have hy : y ≠ 0 := by
        rintro rfl
        rw [mul_zero] at h
        omega
      refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, h⟩
      · exact Nat.le_of_dvd hn ⟨y, h.symm⟩
      · exact Nat.le_of_dvd hn ⟨x, by rw [mul_comm]; exact h.symm⟩
  · have hB : (Int.divisorsAntidiag (n : ℤ)).card = 2 * n.divisors.card := by
      rw [Int.divisorsAntidiag_natCast, Finset.card_disjUnion, Finset.card_map, Finset.card_map, hA]
      ring
    rw [← hB]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.mem_divisorsAntidiag]
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, hnpos.ne'⟩
    · rintro ⟨h, _⟩
      have hxd : x ∣ (n : ℤ) := ⟨y, h.symm⟩
      have hyd : y ∣ (n : ℤ) := ⟨x, by rw [mul_comm]; exact h.symm⟩
      have h1 := Int.le_of_dvd hnpos hxd
      have h2 := Int.le_of_dvd hnpos hyd
      have h3 := Int.le_of_dvd hnpos (neg_dvd.2 hxd)
      have h4 := Int.le_of_dvd hnpos (neg_dvd.2 hyd)
      exact ⟨⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩, h⟩

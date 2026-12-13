import OMAStatements.S_mo_343823
import Mathlib

namespace OMA.P_mo_343823

open OMA.S_mo_343823 Polynomial

theorem hyp_form {R : Type} [CommRing R] (d : ℕ) :
    ∃ g : R[X], hypClass (R := R) d = C (d : R) * X + X ^ 2 * g := by
  induction d with
  | zero => exact ⟨0, by simp [hypClass]⟩
  | succ d ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g - C (d : R) - X * g, ?_⟩
    have e : hypClass (R := R) (d + 1) = hypClass d + X - X * hypClass d := by
      unfold hypClass; ring
    rw [e, hg]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

theorem prod_form {R : Type} [CommRing R] : ∀ (r : ℕ) (d : Fin r → ℕ),
    ∃ g : R[X], ∏ i : Fin r, hypClass (R := R) (d i) =
      C (∏ i : Fin r, (d i : R)) * X ^ r + X ^ (r + 1) * g := by
  intro r
  induction r with
  | zero => intro d; exact ⟨0, by simp⟩
  | succ r ih =>
    intro d
    obtain ⟨g', hg'⟩ := ih (fun i => d i.succ)
    obtain ⟨g, hg⟩ := hyp_form (R := R) (d 0)
    refine ⟨C (d 0 : R) * g' + g * C (∏ i : Fin r, (d i.succ : R)) + X * g * g', ?_⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hg, hg', C_mul]
    ring

theorem euler_congr (n : ℕ) (p q : ℤ[X]) (h : k0Eq n p q) : eulerChar n p = eulerChar n q := by
  have h' : X ^ (n + 1) ∣ p - q := h
  obtain ⟨g, hg⟩ := h'
  have e : p = q + X ^ (n + 1) * g := by rw [← hg]; ring
  unfold eulerChar
  apply Finset.sum_congr rfl
  intro k hk
  rw [e, coeff_add, coeff_X_pow_mul', if_neg (by have := Finset.mem_range.mp hk; omega), add_zero]

theorem euler_one_sub_mul (n : ℕ) (p : ℤ[X]) : eulerChar n ((1 - X) * p) = p.coeff n := by
  unfold eulerChar
  have e : (1 - X) * p = p - X * p := by ring
  rw [e]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, coeff_sub, coeff_X_mul]
    ring

theorem coeff_pow (m n : ℕ) : ((1 - X : ℤ[X]) ^ m).coeff n = (-1) ^ n * (m.choose n : ℤ) := by
  induction m generalizing n with
  | zero => cases n <;> simp [coeff_one]
  | succ m ih =>
    have e : (1 - X : ℤ[X]) ^ (m + 1) = (1 - X) ^ m - X * (1 - X) ^ m := by ring
    rw [e]
    cases n with
    | zero => rw [coeff_sub, coeff_X_mul_zero, ih]; simp
    | succ n =>
      rw [coeff_sub, coeff_X_mul, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

theorem euler_prod (n : ℕ) (d : Fin n → ℕ) :
    eulerChar n (∏ i : Fin n, hypClass (R := ℤ) (d i)) = ∏ i : Fin n, (d i : ℤ) := by
  obtain ⟨g, hg⟩ := prod_form (R := ℤ) n d
  have hk : k0Eq n (∏ i : Fin n, hypClass (R := ℤ) (d i))
      (C (∏ i : Fin n, (d i : ℤ)) * X ^ n) := by
    unfold k0Eq
    exact ⟨g, by rw [hg]; ring⟩
  rw [euler_congr n _ _ hk]
  simp only [eulerChar, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq']
  simp

theorem euler_sub (n : ℕ) (p q : ℤ[X]) : eulerChar n (p - q) = eulerChar n p - eulerChar n q := by
  simp only [eulerChar, coeff_sub, Finset.sum_sub_distrib]

theorem euler_one (n : ℕ) : eulerChar n 1 = 1 := by
  simp [eulerChar, coeff_one]

end OMA.P_mo_343823

open Polynomial in
/-- hypClass d = dX + X²g by induction, products follow by induction on r; Euler characteristic of (1-X)p telescopes to a coefficient, and coefficients of (1-X)^m are signed binomials; the rest is direct. -/
theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro R _ d
    obtain ⟨g, hg⟩ := OMA.P_mo_343823.hyp_form (R := R) d
    unfold OMA.S_mo_343823.codimFiltration
    exact ⟨g, by rw [hg, smul_eq_C_mul]; ring⟩
  · intro R _ r d
    obtain ⟨g, hg⟩ := OMA.P_mo_343823.prod_form (R := R) r d
    unfold OMA.S_mo_343823.k0Eq
    exact ⟨g, by rw [hg, smul_eq_C_mul]; ring⟩
  · intro R _ n p q hn y z rY rZ degY degZ hy hrY hz hrZ
    subst hn
    have hrY' : X ^ (p + 1) ∣ rY := hrY
    have hrZ' : X ^ (q + 1) ∣ rZ := hrZ
    obtain ⟨a, rfl⟩ := hrY'
    obtain ⟨b, rfl⟩ := hrZ'
    unfold OMA.S_mo_343823.k0Eq
    refine ⟨C degY * b + a * C degZ + X * a * b, ?_⟩
    rw [hy, hz]
    simp only [smul_eq_C_mul, C_mul]
    ring
  · exact OMA.P_mo_343823.euler_congr
  · exact OMA.P_mo_343823.euler_prod
  · intro n m h1 h2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', OMA.P_mo_343823.euler_one_sub_mul, OMA.P_mo_343823.coeff_pow,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · intro n
    rw [pow_succ', OMA.P_mo_343823.euler_one_sub_mul, OMA.P_mo_343823.coeff_pow, Nat.choose_self]
    simp
  · intro n d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    show OMA.S_mo_343823.eulerChar n (1 - (1 - X) ^ (d' + 1)) =
      1 - (-1 : ℤ) ^ n * ((d' + 1 - 1).choose n : ℤ)
    rw [OMA.P_mo_343823.euler_sub, OMA.P_mo_343823.euler_one, pow_succ',
      OMA.P_mo_343823.euler_one_sub_mul, OMA.P_mo_343823.coeff_pow, Nat.add_sub_cancel]
  · intro n d hpos h
    have h1 := OMA.P_mo_343823.euler_congr n _ _ h
    rw [OMA.P_mo_343823.euler_prod] at h1
    have h2 : (0 : ℤ) < ∏ i : Fin n, (d i : ℤ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hpos i)
    have h3 : OMA.S_mo_343823.eulerChar n 0 = 0 := by simp [OMA.S_mo_343823.eulerChar]
    rw [h3] at h1
    exact absurd h1 h2.ne'
  · intro m hm
    have : NeZero m := ⟨by omega⟩
    refine ⟨?_, ZMod.intCast_surjective, ?_⟩
    · intro x y hxy
      have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
      exact mul_left_cancel₀ hm' hxy
    · intro x
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  · intro m hm
    have : Fact (1 < m) := ⟨by omega⟩
    exact zero_ne_one
  · intro G _ φ h1 h2 r ms hpos
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have hz : φ (0, [m]) = 0 := by
        have := h2 m (hpos m List.mem_cons_self)
        simpa using this
      have e := h1 0 r [m] ms
      simp only [zero_add, List.singleton_append] at e
      rw [e, hz, zero_add]
      exact ih (fun m' hm' => hpos m' (List.mem_cons_of_mem _ hm'))

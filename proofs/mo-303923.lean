import OMAStatements.S_mo_303923

open scoped Padic

namespace OMA.P_mo_303923

theorem cancel_pow {R : Type} [CommRing R] (p : ℕ)
    (inj : Function.Injective (fun z : R => (p : R) * z)) (n : ℕ) (z : R)
    (h : (p : R) ^ n * z = 0) : z = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply inj
    change (p : R) * ((p : R) ^ n * z) = (p : R) * 0
    rw [mul_zero, ← mul_assoc, ← pow_succ']
    exact h

theorem unit_exists (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 1 ≤ j) :
    ∃ v : ℤ_[p]ˣ, (v : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ j := by
  have hnon : -((p : ℤ_[p]) ^ j) ∈ nonunits ℤ_[p] := by
    rw [PadicInt.mem_nonunits, norm_neg, norm_pow, PadicInt.norm_p]
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    exact pow_lt_one₀ h0 h1 (by omega)
  have hu : IsUnit (1 - -((p : ℤ_[p]) ^ j)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hnon
  obtain ⟨v, hv⟩ := hu
  exact ⟨v, by rw [hv]; ring⟩

theorem coeff_zero (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (ι : ℤ_[p] →+* R)
    (β c : R) (N : ℕ) (hc : (p : R) ^ N = β * c)
    (sep : OMA.S_mo_303923.SeparatedAt p R)
    (inj : Function.Injective (fun z : R => (p : R) * z))
    (D : R → R) (a : ℤ_[p]ˣ → ℕ → R)
    (H : ∀ (u : ℤ_[p]ˣ) (x : R) (m : ℕ), ∃ L : ℕ, ∀ l ≥ L,
      (p : R) ^ m ∣ D (ι u * (1 + β * x)) - ∑ i ∈ Finset.range l, a u i * x ^ i)
    (E : ∀ u : ℤ_[p]ˣ, D (ι u) = 0) (u : ℤ_[p]ˣ) (i : ℕ) : a u i * c ^ i = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    apply sep
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    obtain ⟨v, hv⟩ := unit_exists p (N + k) (by omega)
    obtain ⟨L, hL⟩ := H u (c * (p : R) ^ k) (k * i + k)
    have h1 := hL (max L (i + 1)) (le_max_left _ _)
    have ht : ι u * (1 + β * (c * (p : R) ^ k)) = ι ((u * v : ℤ_[p]ˣ) : ℤ_[p]) := by
      rw [Units.val_mul, map_mul, hv, map_add, map_one, map_pow, map_natCast, pow_add, hc]
      ring
    rw [ht, E, zero_sub, dvd_neg] at h1
    set l := max L (i + 1) with hl
    have hil : i ∈ Finset.range l := by
      rw [Finset.mem_range]
      have := le_max_right L (i + 1)
      omega
    rw [← Finset.add_sum_erase _ _ hil] at h1
    have h2 : (p : R) ^ (k * i + k) ∣
        ∑ j ∈ (Finset.range l).erase i, a u j * (c * (p : R) ^ k) ^ j := by
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_erase] at hj
      rcases lt_or_gt_of_ne hj.1 with hlt | hgt
      · rw [mul_pow, ← mul_assoc, ih j hlt, zero_mul]
        exact dvd_zero _
      · have : (p : R) ^ (k * i + k) ∣ ((p : R) ^ k) ^ j := by
          rw [← pow_mul]
          apply pow_dvd_pow
          nlinarith
        rw [mul_pow, ← mul_assoc]
        exact Dvd.dvd.mul_left this _
    have h3 : (p : R) ^ (k * i + k) ∣ a u i * (c * (p : R) ^ k) ^ i :=
      (dvd_add_left h2).1 h1
    obtain ⟨q, hq⟩ := h3
    refine ⟨q, ?_⟩
    have h4 : (p : R) ^ (k * i) * (a u i * c ^ i - (p : R) ^ k * q) = 0 := by
      have : a u i * (c * (p : R) ^ k) ^ i = (p : R) ^ (k * i) * (a u i * c ^ i) := by
        rw [mul_pow, ← pow_mul]
        ring
      rw [this, pow_add] at hq
      rw [mul_sub, hq]
      ring
    have h5 := cancel_pow p inj _ _ h4
    exact sub_eq_zero.1 h5

end OMA.P_mo_303923

/-- If F and G agree at the unit points then substituting x = c p^k (with beta c = p^N) lands on unit points again, so the truncated series vanish p-adically; a strong induction with p-torsion-freeness and separatedness kills each coefficient, and then separatedness gives F = G on the whole family; the converse is x = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_303923.main := by
  intro p _ R _ ι β N hβ sep inj F G a H
  constructor
  · intro E
    have ha : ∀ (u : ℤ_[p]ˣ) (i : ℕ), a u i = 0 := by
      obtain ⟨c, hc⟩ := hβ
      intro u i
      have h0 := OMA.P_mo_303923.coeff_zero p R ι β c N hc sep inj
        (fun t => F R (RingHom.id R) t - G R (RingHom.id R) t) a
        (fun u x m => by
          obtain ⟨L, hL⟩ := H R sep (RingHom.id R) u x m
          refine ⟨L, fun l hl => ?_⟩
          have := hL l hl
          simpa only [RingHom.id_apply] using this)
        (fun u => by simp only [E u, sub_self]) u i
      apply OMA.P_mo_303923.cancel_pow p inj (N * i)
      rw [pow_mul, hc, mul_pow]
      calc β ^ i * c ^ i * a u i = β ^ i * (a u i * c ^ i) := by ring
        _ = 0 := by rw [h0, mul_zero]
    refine ⟨ha, ?_⟩
    intro S _ sepS φ t ht
    obtain ⟨u, x, rfl⟩ := ht
    rw [← sub_eq_zero]
    apply sepS
    intro m
    obtain ⟨L, hL⟩ := H S sepS φ u x m
    have := hL L le_rfl
    simpa only [ha, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] using this
  · rintro ⟨-, h⟩ u
    refine h R sep (RingHom.id R) (ι u) ⟨u, 0, ?_⟩
    simp

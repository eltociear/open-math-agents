import OMAStatements.S_mo_304077
import Mathlib

namespace OMA.P304077
open OMA.S_mo_304077

lemma geom_mul (q' : ℕ) : ∀ m, geomSum (q' + 1) m * q' + 1 = (q' + 1) ^ m
  | 0 => by simp [geomSum]
  | m + 1 => by
    have h := geom_mul q' m
    simp only [geomSum, pow_succ]
    rw [← h]; ring

lemma geom_one : ∀ m, geomSum 1 m = m
  | 0 => rfl
  | m + 1 => by simp [geomSum, geom_one m]

lemma lte (ℓ e n u : ℕ) (hℓ : ℓ.Prime) (he : 1 ≤ e) (h2 : ℓ = 2 → 2 ≤ e) (hu : ¬ ℓ ∣ u) :
    ∃ t, geomSum (1 + u * ℓ ^ e) (ℓ ^ n) = ℓ ^ n * t ∧ Nat.Coprime t ℓ := by
  have := Fact.mk hℓ
  set S := geomSum (1 + u * ℓ ^ e) (ℓ ^ n) with hS
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hk : u * ℓ ^ e ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hℓ.ne_zero)
  have hgeom : S * (u * ℓ ^ e) + 1 = (1 + u * ℓ ^ e) ^ (ℓ ^ n) := by
    rw [hS, add_comm 1]; exact geom_mul _ _
  have hN : ℓ ^ n ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hx1 : 1 < 1 + u * ℓ ^ e := by omega
  have hSpos : S ≠ 0 := by
    intro h; rw [h] at hgeom
    have := Nat.one_lt_pow hN hx1
    omega
  have hsub : (1 + u * ℓ ^ e) ^ (ℓ ^ n) - 1 = S * (u * ℓ ^ e) := by omega
  have hvk : padicValNat ℓ (u * ℓ ^ e) = e := by
    rw [padicValNat.mul hu0 (pow_ne_zero _ hℓ.ne_zero), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hu, zero_add]
  have hvS : padicValNat ℓ (S * (u * ℓ ^ e)) = padicValNat ℓ S + e := by
    rw [padicValNat.mul hSpos hk, hvk]
  have hxnd : ¬ ℓ ∣ 1 + u * ℓ ^ e := by
    intro h
    have : ℓ ∣ u * ℓ ^ e := Dvd.dvd.mul_left (dvd_pow_self ℓ (by omega)) u
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right this).mp (by rwa [add_comm] at h)))
  have hv : padicValNat ℓ S = n := by
    by_cases hl2 : ℓ = 2
    · subst hl2
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [hS, show geomSum (1 + u * 2 ^ e) (2 ^ 0) = 1 from rfl]; simp
      · have he2 := h2 rfl
        obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
        have key := padicValNat.pow_two_sub_one hx1 hxnd hN
          (by rw [Nat.even_pow]; exact ⟨even_two, by omega⟩)
        have hp1 : padicValNat 2 (1 + u * 2 ^ (f + 2) + 1) = 1 := by
          have : 1 + u * 2 ^ (f + 2) + 1 = 2 * (1 + 2 * (u * 2 ^ f)) := by ring
          rw [this, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
            padicValNat.eq_zero_of_not_dvd (by omega)]
        rw [hsub, hvS, hp1, Nat.add_sub_cancel_left, hvk, padicValNat.prime_pow] at key
        omega
    · have hodd : Odd ℓ := hℓ.odd_of_ne_two hl2
      have key := padicValNat.pow_sub_pow (p := ℓ) hodd hx1 (y := 1)
        (by rw [Nat.add_sub_cancel_left]; exact Dvd.dvd.mul_left (dvd_pow_self ℓ (by omega)) u)
        hxnd hN
      rw [one_pow, hsub, hvS, Nat.add_sub_cancel_left, hvk, padicValNat.prime_pow] at key
      omega
  obtain ⟨t, ht⟩ := (pow_padicValNat_dvd : ℓ ^ padicValNat ℓ S ∣ S)
  rw [hv] at ht
  refine ⟨t, ht, ?_⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
  intro hd
  have := pow_succ_padicValNat_not_dvd (p := ℓ) hSpos
  rw [hv] at this
  apply this
  rw [ht, pow_succ]; exact Nat.mul_dvd_mul_left _ hd

variable {G : Type*} [CommGroup G]

lemma pow_mod_eq {a : G} {N : ℕ} (h : a ^ N = 1) (x : ℕ) : a ^ x = a ^ (x % N) := by
  conv_lhs => rw [← Nat.div_add_mod x N]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

lemma pow_eq_of_modEq {a : G} {N x y : ℕ} (h : a ^ N = 1) (hxy : x ≡ y [MOD N]) :
    a ^ x = a ^ y := by
  rw [pow_mod_eq h x, pow_mod_eq h y, hxy]

lemma iter_pow (σ : G →* G) (ζ : G) (q : ℕ) (h : σ ζ = ζ ^ q) :
    ∀ j k, iterHom σ j (ζ ^ k) = ζ ^ (k * q ^ j)
  | 0, k => by simp [iterHom]
  | j + 1, k => by
    simp only [iterHom, MonoidHom.comp_apply]
    rw [iter_pow σ ζ q h j k, map_pow, h, ← pow_mul]; congr 1; ring

lemma norm_pow (σ : G →* G) (ζ : G) (q : ℕ) (h : σ ζ = ζ ^ q) :
    ∀ m k, normOp σ m (ζ ^ k) = ζ ^ (k * geomSum q m)
  | 0, k => by simp [normOp, geomSum]
  | m + 1, k => by
    simp only [normOp, geomSum]
    rw [norm_pow σ ζ q h m k, iter_pow σ ζ q h, ← pow_add]; congr 1; ring

lemma norm_fix (σ : G →* G) (a : G) (h : σ a = a) (m k : ℕ) :
    normOp σ m (a ^ k) = a ^ (k * m) := by
  rw [norm_pow σ a 1 (by simp [h]), geom_one]

lemma normOp_mul (σ : G →* G) : ∀ m (x y : G), normOp σ m (x * y) = normOp σ m x * normOp σ m y
  | 0, x, y => by simp [normOp]
  | m + 1, x, y => by
    simp only [normOp]; rw [normOp_mul σ m x y, map_mul, mul_mul_mul_comm]

lemma normOp_inv (σ : G →* G) : ∀ m (x : G), normOp σ m x⁻¹ = (normOp σ m x)⁻¹
  | 0, x => by simp [normOp]
  | m + 1, x => by simp only [normOp]; rw [normOp_inv σ m x, map_inv, mul_inv]

lemma normOp_one (σ : G →* G) : ∀ m, normOp σ m (1 : G) = 1
  | 0 => rfl
  | m + 1 => by simp only [normOp]; rw [normOp_one σ m, map_one, mul_one]

lemma iter_comm (σ τ : G →* G) (h : ∀ x, τ (σ x) = σ (τ x)) : ∀ m x, τ (iterHom σ m x) = iterHom σ m (τ x)
  | 0, x => rfl
  | m + 1, x => by
    simp only [iterHom, MonoidHom.comp_apply]; rw [h, iter_comm σ τ h m x]

lemma iter_succ' (σ : G →* G) : ∀ m x, iterHom σ m (σ x) = iterHom σ (m + 1) x
  | 0, x => rfl
  | m + 1, x => by
    simp only [iterHom, MonoidHom.comp_apply] at *
    rw [iter_succ' σ m x]; rfl

lemma norm_comm (σ τ : G →* G) (h : ∀ x, τ (σ x) = σ (τ x)) : ∀ m x, τ (normOp σ m x) = normOp σ m (τ x)
  | 0, x => by simp [normOp]
  | m + 1, x => by
    simp only [normOp]; rw [map_mul, norm_comm σ τ h m x, iter_comm σ τ h]

lemma norm_map {H : Type*} [CommGroup H] (pr : G →* H) (σ : G →* G) (σ' : H →* H)
    (h : ∀ x, pr (σ x) = σ' (pr x)) : ∀ m x, pr (normOp σ m x) = normOp σ' m (pr x)
  | 0, x => by simp [normOp]
  | m + 1, x => by
    have hi : ∀ j y, pr (iterHom σ j y) = iterHom σ' j (pr y) := by
      intro j; induction j with
      | zero => intro y; rfl
      | succ j ih => intro y; simp only [iterHom, MonoidHom.comp_apply]; rw [h, ih]
    simp only [normOp]; rw [map_mul, norm_map pr σ σ' h m x, hi]

lemma telescope (σ : G →* G) (b : G) : ∀ m, normOp σ m (σ b * b⁻¹) = iterHom σ m b * b⁻¹
  | 0 => by simp [normOp, iterHom]
  | m + 1 => by
    simp only [normOp]
    rw [telescope σ b m, map_mul, map_inv, iter_succ']
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

lemma sigma_norm (σ : G →* G) : ∀ m x, σ (normOp σ m x) * x = normOp σ m x * iterHom σ m x
  | 0, x => by simp [normOp, iterHom]
  | m + 1, x => by
    simp only [normOp]
    have ih := sigma_norm σ m x
    have e1 : σ (iterHom σ m x) = iterHom σ (m + 1) x := rfl
    rw [map_mul, e1, mul_right_comm, ih]

lemma normSurj (σ : G →* G) (ℓ e n u : ℕ) (ζ : G) (hℓ : ℓ.Prime) (he : 1 ≤ e)
    (h2 : ℓ = 2 → 2 ≤ e) (hu : ¬ ℓ ∣ u) (hζ : ζ ^ (ℓ ^ (e + n)) = 1)
    (hσζ : σ ζ = ζ ^ (1 + u * ℓ ^ e)) (r : ℕ) :
    ∃ m, normOp σ (ℓ ^ n) (ζ ^ m) = (ζ ^ (ℓ ^ n)) ^ r := by
  obtain ⟨t, ht, hct⟩ := lte ℓ e n u hℓ he h2 hu
  have hle : 1 < ℓ ^ e := Nat.one_lt_pow (by omega) hℓ.one_lt
  obtain ⟨x, -, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_right e hct) hle
  refine ⟨r * x, ?_⟩
  rw [norm_pow σ ζ _ hσζ, ht, ← pow_mul]
  have hζ' : ζ ^ (ℓ ^ n * ℓ ^ e) = 1 := by rw [← pow_add, add_comm]; exact hζ
  apply pow_eq_of_modEq hζ'
  have h1 : t * x ≡ 1 [MOD ℓ ^ e] := by
    unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt hle]
  have h3 := (Nat.ModEq.mul_left' (ℓ ^ n) h1).mul_right r
  have e1 : r * x * (ℓ ^ n * t) = ℓ ^ n * (t * x) * r := by ring
  rw [e1]; simpa using h3

lemma core (σ : G →* G) (ℓ e n u s : ℕ) (ζ a : G) (hℓ : ℓ.Prime) (he : 1 ≤ e)
    (h2 : ℓ = 2 → 2 ≤ e) (hu : ¬ ℓ ∣ u) (hs : Nat.Coprime ℓ s) (hs1 : 1 ≤ s)
    (hζ : ζ ^ (ℓ ^ (e + n)) = 1) (hσζ : σ ζ = ζ ^ (1 + u * ℓ ^ e))
    (hσa : σ a = a) (ha : a ^ (s * ℓ ^ e) = 1)
    (hY : ∀ k, (a ^ k) ^ (ℓ ^ e) = 1 → ∃ r : ℕ, a ^ k = (ζ ^ (ℓ ^ n)) ^ r) :
    ∃ m₁ m₂ : ℕ, normOp σ (ℓ ^ n) (a ^ (ℓ ^ e * m₁) * ζ ^ m₂) = a := by
  have hle : 1 < ℓ ^ e := Nat.one_lt_pow (by omega) hℓ.one_lt
  have hcop : Nat.Coprime s (ℓ ^ e) := Nat.Coprime.pow_right e hs.symm
  obtain ⟨s', -, hs''⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hle
  have hy : (a ^ (s * s')) ^ (ℓ ^ e) = 1 := by
    rw [← pow_mul, show s * s' * ℓ ^ e = s * ℓ ^ e * s' by ring, pow_mul, ha, one_pow]
  obtain ⟨r, hr⟩ := hY _ hy
  obtain ⟨m₂, hm₂⟩ := normSurj σ ℓ e n u ζ hℓ he h2 hu hζ hσζ r
  have hm1 : ∃ m₁, ℓ ^ (e + n) * m₁ ≡ 1 [MOD s] := by
    rcases Nat.eq_or_lt_of_le hs1 with h | h
    · subst h; exact ⟨0, Nat.modEq_one⟩
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_left (e + n) hs) h
      exact ⟨m, by unfold Nat.ModEq; rw [hm, Nat.mod_eq_of_lt h]⟩
  obtain ⟨m₁, hm₁⟩ := hm1
  refine ⟨m₁, m₂, ?_⟩
  rw [normOp_mul, hm₂, ← hr, norm_fix σ a hσa, ← pow_add]
  conv_rhs => rw [← pow_one a]
  apply pow_eq_of_modEq ha
  have e1 : ℓ ^ e * m₁ * ℓ ^ n = ℓ ^ (e + n) * m₁ := by rw [pow_add]; ring
  rw [e1]
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
  · have := hm₁.add ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right s s'))
    simpa using this
  · have h0 : ℓ ^ (e + n) * m₁ ≡ 0 [MOD ℓ ^ e] :=
      (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right (pow_dvd_pow ℓ (by omega)) _)
    have h1 : s * s' ≡ 1 [MOD ℓ ^ e] := by
      unfold Nat.ModEq; rw [hs'', Nat.mod_eq_of_lt hle]
    simpa using h0.add h1

lemma iter_invol (σ : G →* G) (h : ∀ x, σ (σ x) = x) : ∀ k x, iterHom σ (2 * k + 1) x = σ x
  | 0, x => rfl
  | k + 1, x => by
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [e]
    show σ (σ (iterHom σ (2 * k + 1) x)) = σ x
    rw [h, iter_invol σ h k x]

end OMA.P304077

open OMA.S_mo_304077 OMA.P304077 in
/-- LTE via padicValNat gives the norm exponent ℓ^n·t with t prime to ℓ; norms of roots of unity
then hit everything by CRT; the rest is commutative-group bookkeeping plus Hilbert 90. -/
theorem OMA.solution : type_of% @OMA.S_mo_304077.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun ℓ e n u hℓ he h2 hu => lte ℓ e n u hℓ he h2 hu
    · intro G _ σ ℓ e n u ζ hℓ he h2 hu hζ hσζ r
      exact normSurj σ ℓ e n u ζ hℓ he h2 hu hζ hσζ r
    · intro G _ σ ℓ n s a hs hs1 hσa ha
      rcases Nat.eq_or_lt_of_le hs1 with h | h
      · subst h
        refine ⟨0, ?_⟩
        rw [norm_fix σ a hσa]; simp only [pow_one] at ha; simp [ha]
      · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_left n hs) h
        refine ⟨m, ?_⟩
        rw [norm_fix σ a hσa, pow_mod_eq ha, mul_comm, hm, pow_one]
    · intro G _ σ ℓ e n u s ζ a hℓ he h2 hu hs hs1 hζ hσζ hσa ha hY
      refine core σ ℓ e n u s ζ a hℓ he h2 hu hs hs1 hζ hσζ hσa ha ?_
      intro k hk
      exact hY _ (by rw [map_pow, hσa]) hk
  · refine ⟨?_, ?_, ?_⟩
    · intro G _ σ J hJ hJσ x
      rw [hJσ, hJ]
    · intro G _ σ J hJ hJσ h x
      have := h x
      rwa [hJσ, hJ] at this
    · intro G _ σ J ℓ n x₀ hℓ hl2 hn hJ hJσ hit hx₀ h
      have hσσ : ∀ x, σ (σ x) = x := by
        intro x; have := h x; rwa [hJσ, hJ] at this
      have hodd : Odd (ℓ ^ n) := (hℓ.odd_of_ne_two hl2).pow
      obtain ⟨k, hk⟩ := hodd
      apply hx₀
      have := hit x₀
      rw [hk, iter_invol σ hσσ] at this
      exact this
  · intro K I _ _ pr σK JK σI JI ℓ e n u s ζ hℓ he h2 hu hs hs1 hσK hJK hJσK hσI hJI hJσI
      hprσ hprJ hprζ hζ hσζ hX hY hH90 a α hα
    intro β b
    have hσa : σI a = pr α * a := mul_inv_eq_iff_eq_mul.mp hα
    have hb1 : σI b * b⁻¹ = pr β := by
      show σI (a * (JI a)⁻¹) * (a * (JI a)⁻¹)⁻¹ = pr (α * (JK α)⁻¹)
      simp only [map_mul, map_inv, ← hJσI, hσa, hprJ]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
    have hN2 : pr (normOp σK (ℓ ^ n) β) = 1 := by
      rw [norm_map pr σK σI hprσ, ← hb1, telescope, hσI, mul_inv_cancel]
    have hN3 : σK (normOp σK (ℓ ^ n) β) = normOp σK (ℓ ^ n) β := by
      have := sigma_norm σK (ℓ ^ n) β
      rw [hσK] at this; exact mul_right_cancel this
    have hN4 : normOp σK (ℓ ^ n) β * JK (normOp σK (ℓ ^ n) β) = 1 := by
      rw [norm_comm σK JK hJσK, ← normOp_mul]
      have : β * JK β = 1 := by
        show α * (JK α)⁻¹ * JK (α * (JK α)⁻¹) = 1
        rw [map_mul, map_inv, hJK]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
      rw [this, normOp_one]
    refine ⟨hb1, hN2, hN3, hN4, ?_⟩
    set x := normOp σK (ℓ ^ n) β with hxdef
    have hxs := hX x hN2 hN3 hN4
    obtain ⟨m₁, m₂, hm⟩ := core σK ℓ e n u s ζ x hℓ he h2 hu hs hs1 hζ hσζ hN3 hxs
      (fun k hk => hY _ (by rw [map_pow, hN2, one_pow]) (by rw [map_pow, hN3]) hk)
    set w := x ^ (ℓ ^ e * m₁) * ζ ^ m₂ with hw
    have hprw : pr w = 1 := by rw [hw, map_mul, map_pow, map_pow, hN2, hprζ]; simp
    obtain ⟨γ, hγ⟩ := hH90 (β * w⁻¹) (by rw [normOp_mul, normOp_inv, hm, mul_inv_cancel])
    have hβ : β = w * (σK γ * γ⁻¹) := by
      rw [mul_comm]; exact mul_inv_eq_iff_eq_mul.mp hγ
    have h5 : σI b * b⁻¹ = σI (pr γ) * (pr γ)⁻¹ := by
      rw [hb1, hβ, map_mul, hprw, one_mul, map_mul, map_inv, hprσ]
    refine ⟨w, γ, hprw, hm, hβ, h5, ?_⟩
    have h6 : σI b = σI (pr γ) * (pr γ)⁻¹ * b := mul_inv_eq_iff_eq_mul.mp h5
    rw [map_mul, map_inv, h6]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
  · refine ⟨?_, ?_⟩
    · intro K I _ _ pr σI JI a α δ hα hδ b
      have hσa : σI a = pr α * a := mul_inv_eq_iff_eq_mul.mp hα
      have hJa : JI a = a⁻¹ * pr δ := eq_inv_mul_of_mul_eq hδ
      show σI (a * (JI a)⁻¹) * (a * (JI a)⁻¹)⁻¹ = pr α ^ 2 * (pr δ * (σI (pr δ))⁻¹)
      simp only [hJa, map_mul, map_inv, hσa]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_pow]; abel
    · intro K I _ _ pr JK σI JI a α δ hJσI hprJ hα hδ
      have hσa : σI a = pr α * a := mul_inv_eq_iff_eq_mul.mp hα
      have h1 : σI (pr δ) * (pr δ)⁻¹ = pr (α * JK α) := by
        rw [← hδ]; simp only [map_mul, ← hJσI, hσa, hprJ]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
      refine ⟨h1, ?_⟩
      have h1' : σI (pr δ) = pr (α * JK α) * pr δ := mul_inv_eq_iff_eq_mul.mp h1
      rw [h1']; simp only [map_mul, map_inv]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_pow]; abel

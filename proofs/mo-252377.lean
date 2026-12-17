import OMAStatements.S_mo_252377
import Mathlib

namespace OMA.P_mo_252377
open OMA.S_mo_252377

lemma mem_dual {d : ℕ} (C : Set (Fin d → ℚ)) (f : Fin d → ℚ) :
    f ∈ dualLattice C ↔ ∀ c ∈ C, ∃ z : ℤ, (∑ i : Fin d, f i * c i) = (z : ℚ) := Iff.rfl

lemma mem_inv2 {d : ℕ} (C : Set (Fin d → ℚ)) (f : Fin d → ℚ) :
    f ∈ dualLatticeInv2 C ↔
      ∀ c ∈ C, ∃ (z : ℤ) (k : ℕ), (∑ i : Fin d, f i * c i) = (z : ℚ) / (2 : ℚ) ^ k := Iff.rfl

lemma mem_loc2 {d : ℕ} (C : Set (Fin d → ℚ)) (f : Fin d → ℚ) :
    f ∈ dualLatticeLoc2 C ↔
      ∀ c ∈ C, ∃ (z : ℤ) (m : ℤ), Odd m ∧ (∑ i : Fin d, f i * c i) = (z : ℚ) / (m : ℚ) := Iff.rfl

lemma int_of_both {q : ℚ} (h1 : ∃ (z : ℤ) (k : ℕ), q = (z : ℚ) / (2 : ℚ) ^ k)
    (h2 : ∃ (z : ℤ) (m : ℤ), Odd m ∧ q = (z : ℚ) / (m : ℚ)) : ∃ z : ℤ, q = (z : ℚ) := by
  obtain ⟨z, k, rfl⟩ := h1
  obtain ⟨z', m, hm, h⟩ := h2
  have hm0 : (m : ℚ) ≠ 0 := by
    have : m ≠ 0 := by rintro rfl; norm_num at hm
    exact_mod_cast this
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_eq_div_iff h2k hm0] at h
  have hint : z * m = z' * 2 ^ k := by exact_mod_cast h
  have hcop : IsCoprime ((2 : ℤ) ^ k) m := by
    apply IsCoprime.pow_left
    rw [Prime.coprime_iff_not_dvd Int.prime_two, ← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hm
  have hd : (2 : ℤ) ^ k ∣ z := hcop.dvd_of_dvd_mul_right ⟨z', by rw [hint]; ring⟩
  obtain ⟨w, rfl⟩ := hd
  exact ⟨w, by push_cast; field_simp⟩

lemma mem_s8 {v : Fin 2 → ℚ} :
    v ∈ smoothLattice8 ↔ ∃ x y : ℤ, v 0 = 18 * x + 25 * y ∧ v 1 = 9 * x + 10 * y := by
  unfold smoothLattice8
  rw [SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, y, ?_, ?_⟩ <;> simp [cp2SqVec, cp4Vec] <;> ring
  · rintro ⟨x, y, h0, h1⟩
    refine ⟨x, y, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, h0, h1] <;> ring

lemma mem_pl8 {v : Fin 2 → ℚ} :
    v ∈ plLattice8 ↔ ∃ x y w : ℤ, v 0 = 18 * x + 25 * y ∧
      v 1 = 9 * x + 10 * y + 360 / 7 * w := by
  unfold plLattice8
  rw [SetLike.mem_coe, Submodule.mem_span_insert]
  constructor
  · rintro ⟨x, z, hz, rfl⟩
    obtain ⟨y, w, rfl⟩ := Submodule.mem_span_pair.mp hz
    refine ⟨x, y, w, ?_, ?_⟩ <;> simp [cp2SqVec, cp4Vec, milnorPL8Vec] <;> ring
  · rintro ⟨x, y, w, h0, h1⟩
    refine ⟨x, y • cp4Vec + w • milnorPL8Vec, Submodule.mem_span_pair.mpr ⟨y, w, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, milnorPL8Vec, h0, h1] <;> ring

lemma pl8_of {v : Fin 2 → ℚ} (a s : ℤ) (h0 : v 0 = a) (h1 : 7 * v 1 - a = 45 * s) :
    v ∈ plLattice8 := by
  rw [mem_pl8]
  refine ⟨10 * s - 143 * (a + 45 * s), 103 * (a + 45 * s) - 9 * s, 5 * (a + 45 * s), ?_, ?_⟩
  · rw [h0]; push_cast; ring
  · push_cast; linarith

lemma ds8_iff (g : Fin 2 → ℚ) : g ∈ dualLattice smoothLattice8 ↔
    (∃ z1 : ℤ, 18 * g 0 + 9 * g 1 = z1) ∧ (∃ z2 : ℤ, 25 * g 0 + 10 * g 1 = z2) := by
  rw [mem_dual]
  constructor
  · intro h
    obtain ⟨z1, h1⟩ := h cp2SqVec (Submodule.subset_span (by simp))
    obtain ⟨z2, h2⟩ := h cp4Vec (Submodule.subset_span (by simp))
    rw [Fin.sum_univ_two] at h1 h2
    simp [cp2SqVec, cp4Vec] at h1 h2
    exact ⟨⟨z1, by linarith⟩, ⟨z2, by linarith⟩⟩
  · rintro ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩ c hc
    obtain ⟨x, y, hc0, hc1⟩ := mem_s8.mp hc
    refine ⟨x * z1 + y * z2, ?_⟩
    rw [Fin.sum_univ_two, hc0, hc1]
    push_cast
    linear_combination (x : ℚ) * h1 + (y : ℚ) * h2

lemma dpl8_iff (g : Fin 2 → ℚ) : g ∈ dualLattice plLattice8 ↔
    (∃ u : ℤ, g 0 + g 1 / 7 = u) ∧ (∃ t : ℤ, 45 / 7 * g 1 = t) := by
  rw [mem_dual]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h ![1, 1 / 7] (pl8_of 1 0 (by simp) (by simp))
    obtain ⟨t, ht⟩ := h ![0, 45 / 7] (pl8_of 0 1 (by simp) (by norm_num))
    rw [Fin.sum_univ_two] at hu ht
    simp at hu ht
    exact ⟨⟨u, by linarith⟩, ⟨t, by linarith⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩ c hc
    obtain ⟨x, y, w, hc0, hc1⟩ := mem_pl8.mp hc
    refine ⟨u * (18 * x + 25 * y) + t * (x + y) + 8 * t * w, ?_⟩
    rw [Fin.sum_univ_two, hc0, hc1]
    push_cast
    linear_combination (18 * (x : ℚ) + 25 * y) * hu + ((x : ℚ) + y + 8 * w) * ht

lemma span3_iff (f : Fin 2 → ℚ) :
    f ∈ Submodule.span ℤ ({p1SqDual, p2Dual, l2Dual} : Set (Fin 2 → ℚ)) ↔
      ∃ i j k : ℤ, f 0 = i - k / 45 ∧ f 1 = j + 7 * k / 45 := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    obtain ⟨j, k, rfl⟩ := Submodule.mem_span_pair.mp hz
    refine ⟨i, j, k, ?_, ?_⟩ <;> simp [p1SqDual, p2Dual, l2Dual] <;> ring
  · rintro ⟨i, j, k, h0, h1⟩
    refine ⟨i, j • p2Dual + k • l2Dual, Submodule.mem_span_pair.mpr ⟨j, k, rfl⟩, ?_⟩
    funext n
    fin_cases n <;> simp [p1SqDual, p2Dual, l2Dual, h0, h1] <;> ring

lemma span2_iff (f : Fin 2 → ℚ) :
    f ∈ Submodule.span ℤ ({p1SqDual, l2Dual} : Set (Fin 2 → ℚ)) ↔
      ∃ i k : ℤ, f 0 = i - k / 45 ∧ f 1 = 7 * k / 45 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨i, k, rfl⟩
    refine ⟨i, k, ?_, ?_⟩ <;> simp [p1SqDual, l2Dual] <;> ring
  · rintro ⟨i, k, h0, h1⟩
    refine ⟨i, k, ?_⟩
    funext n
    fin_cases n <;> simp [p1SqDual, l2Dual, h0, h1] <;> ring

lemma s8_sub_pl8 : smoothLattice8 ⊆ plLattice8 := by
  intro v hv
  obtain ⟨x, y, h0, h1⟩ := mem_s8.mp hv
  exact mem_pl8.mpr ⟨x, y, 0, h0, by rw [h1]; simp⟩

end OMA.P_mo_252377

open OMA.S_mo_252377 OMA.P_mo_252377 in
/-- Everything is elementary rational arithmetic: explicit lattice bases and Cramer-rule witnesses. -/
theorem OMA.solution : type_of% @OMA.S_mo_252377.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- local-to-global
    intro d C
    ext f
    rw [Set.mem_inter_iff, mem_dual, mem_inv2, mem_loc2]
    constructor
    · intro hf
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨z, hz⟩ := hf c hc
        exact ⟨z, 0, by simp [hz]⟩
      · obtain ⟨z, hz⟩ := hf c hc
        exact ⟨z, 1, odd_one, by simp [hz]⟩
    · rintro ⟨h1, h2⟩ c hc
      exact int_of_both (h1 c hc) (h2 c hc)
  · intro d C₁ C₂ h f hf c hc
    exact hf c (h hc)
  · intro p1 q1; simp only [hirzebruchL1]; ring
  · intro p1 p2 q1 q2; simp only [hirzebruchL1, hirzebruchL2]; ring
  · intro p1 p2 p3 q1 q2 q3; simp only [hirzebruchL1, hirzebruchL2, hirzebruchL3]; ring
  · norm_num [hirzebruchL1, hirzebruchL2, hirzebruchL3]
  · constructor
    · ext v
      simp only [smoothLattice4, plLattice4, hirzebruchL1, Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, by rw [hn]; ring⟩
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [div_eq_iff (by norm_num)] at hz
        linarith
    · ext f
      rw [mem_dual, Set.mem_setOf_eq]
      constructor
      · intro hf
        obtain ⟨z, hz⟩ := hf (fun _ => 3) ⟨1, by norm_num [hirzebruchL1]⟩
        rw [Fin.sum_univ_one] at hz
        exact ⟨z, by rw [eq_div_iff (by norm_num)]; linarith⟩
      · rintro ⟨z, hz⟩ c ⟨w, hw⟩
        refine ⟨z * w, ?_⟩
        simp only [hirzebruchL1] at hw
        rw [Fin.sum_univ_one, hz]
        push_cast
        rw [← hw]
        ring
  · intro v
    rw [mem_s8]
    constructor
    · rintro ⟨x, y, h0, h1⟩
      refine ⟨⟨18 * x + 25 * y, by rw [h0]; push_cast; ring⟩,
        ⟨9 * x + 10 * y, by rw [h1]; push_cast; ring⟩, ⟨x + y, ?_⟩⟩
      simp only [hirzebruchL2]
      rw [h0, h1]
      push_cast
      ring
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨s, hs⟩⟩
      simp only [hirzebruchL2] at hs
      rw [ha, hb, div_eq_iff (by norm_num)] at hs
      refine ⟨-b + 10 * s, b - 9 * s, ?_, ?_⟩
      · rw [ha]; push_cast; linarith
      · rw [hb]; push_cast; ring
  · intro v
    constructor
    · intro hv
      obtain ⟨x, y, w, h0, h1⟩ := mem_pl8.mp hv
      refine ⟨⟨18 * x + 25 * y, by rw [h0]; push_cast; ring⟩, ⟨x + y + 8 * w, ?_⟩⟩
      simp only [hirzebruchL2]
      rw [h0, h1]
      push_cast
      ring
    · rintro ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
      simp only [hirzebruchL2] at hs
      rw [ha, div_eq_iff (by norm_num)] at hs
      exact pl8_of a s ha (by linarith)
  · ext f
    rw [SetLike.mem_coe, span3_iff, ds8_iff]
    constructor
    · rintro ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩
      exact ⟨0, z2 - z1, 10 * z1 - 9 * z2, by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨i, j, k, h0, h1⟩
      exact ⟨⟨18 * i + 9 * j + k, by rw [h0, h1]; push_cast; ring⟩,
        ⟨25 * i + 10 * j + k, by rw [h0, h1]; push_cast; ring⟩⟩
  · ext f
    rw [SetLike.mem_coe, span2_iff, dpl8_iff]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
      exact ⟨u, t, by linarith, by linarith⟩
    · rintro ⟨i, k, h0, h1⟩
      exact ⟨⟨i, by rw [h0, h1]; ring⟩, ⟨k, by rw [h1]; ring⟩⟩
  · constructor
    · rw [ds8_iff]
      exact ⟨⟨9, by norm_num [p2Dual]⟩, ⟨10, by norm_num [p2Dual]⟩⟩
    · rw [dpl8_iff]
      rintro ⟨_, ⟨t, ht⟩⟩
      norm_num [p2Dual] at ht
      have h : ((45 : ℤ) : ℚ) = ((7 * t : ℤ) : ℚ) := by push_cast; linarith
      have h' : (45 : ℤ) = 7 * t := by exact_mod_cast h
      omega
  · intro k
    rw [dpl8_iff]
    simp only [Pi.smul_apply, smul_eq_mul]
    norm_num [p2Dual]
    constructor
    · rintro ⟨_, ⟨t, ht⟩⟩
      have h : ((45 * (k : ℤ) : ℤ) : ℚ) = ((7 * t : ℤ) : ℚ) := by push_cast; linarith
      have h' : 45 * (k : ℤ) = 7 * t := by exact_mod_cast h
      omega
    · rintro ⟨m, rfl⟩
      exact ⟨⟨m, by push_cast; ring⟩, ⟨45 * m, by push_cast; ring⟩⟩
  · intro f hf
    obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩ := (ds8_iff f).mp hf
    obtain ⟨q, ρ, hqρ, hρ0, hρ7⟩ : ∃ q ρ : ℤ, z2 - z1 = 7 * q + ρ ∧ 0 ≤ ρ ∧ ρ < 7 :=
      ⟨(z2 - z1) / 7, (z2 - z1) % 7, by omega, by omega, by omega⟩
    have hcast : ((ρ.toNat : ℕ) : ℚ) = ((ρ : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hρ0
    have hqρ' : ((z2 : ℤ) : ℚ) - z1 = 7 * q + ρ := by exact_mod_cast hqρ
    refine ⟨⟨ρ.toNat, by omega⟩, ?_, ?_⟩
    · beta_reduce
      rw [dpl8_iff]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcast]
      norm_num [p2Dual]
      exact ⟨⟨q, by linarith⟩, ⟨10 * z1 - 9 * z2 + 45 * q, by push_cast; linarith⟩⟩
    · intro r' hr'
      rw [dpl8_iff] at hr'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr'
      norm_num [p2Dual] at hr'
      obtain ⟨_, ⟨t', ht'⟩⟩ := hr'
      have h : ((45 * ((r'.1 : ℕ) : ℤ) : ℤ) : ℚ) = ((25 * z1 - 18 * z2 - 7 * t' : ℤ) : ℚ) := by
        push_cast; linarith
      have h' : 45 * ((r'.1 : ℕ) : ℤ) = 25 * z1 - 18 * z2 - 7 * t' := by exact_mod_cast h
      apply Fin.ext
      show r'.1 = ρ.toNat
      have := r'.2
      omega
  · refine ⟨?_, ?_, ?_⟩
    · ext f
      rw [mem_loc2, mem_loc2]
      constructor
      · intro hf c hc
        exact hf c (s8_sub_pl8 hc)
      · intro hf c hc
        obtain ⟨x, y, w, hc0, hc1⟩ := mem_pl8.mp hc
        obtain ⟨z1, m1, hm1, e1⟩ := hf ![18 * x + 25 * y, 9 * x + 10 * y]
          (mem_s8.mpr ⟨x, y, by simp, by simp⟩)
        obtain ⟨z2, m2, hm2, e2⟩ := hf ![0, 45]
          (mem_s8.mpr ⟨25, -18, by norm_num, by norm_num⟩)
        have hm1' : (m1 : ℚ) ≠ 0 := by
          have : m1 ≠ 0 := by rintro rfl; norm_num at hm1
          exact_mod_cast this
        have hm2' : (m2 : ℚ) ≠ 0 := by
          have : m2 ≠ 0 := by rintro rfl; norm_num at hm2
          exact_mod_cast this
        rw [Fin.sum_univ_two] at e1 e2
        simp at e1 e2
        rw [eq_div_iff hm1'] at e1
        rw [eq_div_iff hm2'] at e2
        refine ⟨7 * z1 * m2 + 8 * w * z2 * m1, 7 * m1 * m2,
          (Odd.mul (Odd.mul ⟨3, by norm_num⟩ hm1) hm2), ?_⟩
        have hden : ((7 * m1 * m2 : ℤ) : ℚ) ≠ 0 := by push_cast; positivity
        rw [eq_div_iff hden, Fin.sum_univ_two, hc0, hc1]
        push_cast
        linear_combination (7 * (m2 : ℚ)) * e1 + (8 * (w : ℚ) * m1) * e2
    · rw [mem_inv2]
      intro c hc
      obtain ⟨z, hz⟩ := ((ds8_iff p2Dual).mpr
        ⟨⟨9, by norm_num [p2Dual]⟩, ⟨10, by norm_num [p2Dual]⟩⟩) c hc
      exact ⟨z, 0, by simp [hz]⟩
    · rw [mem_inv2]
      intro h
      obtain ⟨z, k, hz⟩ := h milnorPL8Vec (Submodule.subset_span (by simp))
      rw [Fin.sum_univ_two] at hz
      norm_num [p2Dual, milnorPL8Vec] at hz
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      rw [eq_div_iff h2k] at hz
      have hq : (((360 * 2 ^ k : ℤ)) : ℚ) = ((7 * z : ℤ) : ℚ) := by push_cast; linarith
      have hz' : (360 * 2 ^ k : ℤ) = 7 * z := by exact_mod_cast hq
      have hcop : IsCoprime (7 : ℤ) (360 * 2 ^ k) :=
        IsCoprime.mul_right (by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num)
          (IsCoprime.pow_right (by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num))
      have hu := hcop.isUnit_of_dvd' (dvd_refl 7) ⟨z, hz'⟩
      rw [Int.isUnit_iff] at hu
      omega

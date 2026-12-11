import OMAStatements.S_mo_278369
import Mathlib

namespace OMA.S_mo_278369

section
variable {F : Type*} [Field F] (D : DiscreteValField F)

theorem v_one' : D.v 1 = 0 := by
  have := D.v_mul 1 1 one_ne_zero one_ne_zero
  simp only [mul_one] at this
  linarith

theorem v_inv' {x : F} (hx : x ≠ 0) : D.v x⁻¹ = - D.v x := by
  have := D.v_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v_one'] at this
  linarith

theorem v_pow' {x : F} (hx : x ≠ 0) : ∀ n : ℕ, D.v (x ^ n) = n * D.v x
  | 0 => by simp [v_one']
  | n + 1 => by
    rw [pow_succ, D.v_mul _ _ (pow_ne_zero n hx) hx, v_pow' hx n]
    push_cast; ring

theorem isInt_add' {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x + y) := by
  by_cases h0 : x = 0
  · simpa [h0] using hy
  by_cases h1 : y = 0
  · simpa [h1] using hx
  by_cases h2 : x + y = 0
  · exact Or.inl h2
  right
  have := D.v_add_ge x y h0 h1 h2
  have hx' := hx.resolve_left h0
  have hy' := hy.resolve_left h1
  rw [min_le_iff] at this
  omega

theorem isInt_mul' {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x * y) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  by_cases h1 : y = 0
  · left; simp [h1]
  right
  rw [D.v_mul x y h0 h1]
  have hx' := hx.resolve_left h0
  have hy' := hy.resolve_left h1
  omega

theorem isInt_neg' {x : F} (hx : isInt D x) : isInt D (-x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  right
  rw [D.v_neg x h0]
  exact hx.resolve_left h0

def intRing : Subring F where
  carrier := {x | isInt D x}
  mul_mem' := fun ha hb => isInt_mul' D ha hb
  one_mem' := Or.inr (v_one' D).ge
  add_mem' := fun ha hb => isInt_add' D ha hb
  zero_mem' := Or.inl rfl
  neg_mem' := fun ha => isInt_neg' D ha

theorem isInt_det' {r : ℕ} (A : Matrix (Fin r) (Fin r) F) (hA : isIntMat D A) :
    isInt D A.det := by
  let A' : Matrix (Fin r) (Fin r) (intRing D) := fun i j => ⟨A i j, hA i j⟩
  have : A.det = (intRing D).subtype A'.det := by
    rw [RingHom.map_det]
    rfl
  rw [this]
  exact (A'.det).2

theorem isInt_t : isInt D D.t := Or.inr (by rw [D.v_t]; norm_num)

theorem isInt_tpow (n : ℕ) : isInt D (D.t ^ n) := (intRing D).pow_mem (isInt_t D) n

theorem isInt_of_v0 {x : F} (h : D.v x = 0) : isInt D x := Or.inr h.ge

end

theorem part1 : Part1 := by
  intro F _ D r GM hGM
  have key : ∀ A : Matrix (Fin r) (Fin r) F, A.det ≠ 0 →
      (A.transpose * GM * A).det = A.det ^ 2 * GM.det ∧
      D.v (A.transpose * GM * A).det = 2 * D.v A.det + D.v GM.det := by
    intro A hA
    have hdet : (A.transpose * GM * A).det = A.det ^ 2 * GM.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    refine ⟨hdet, ?_⟩
    rw [hdet, D.v_mul _ _ (pow_ne_zero 2 hA) hGM, v_pow' D hA]
    push_cast; ring
  have unitv : ∀ U Uinv : Matrix (Fin r) (Fin r) F,
      isIntMat D U → isIntMat D Uinv → U * Uinv = 1 → U.det ≠ 0 ∧ D.v U.det = 0 := by
    intro U Uinv hU hUi hUU
    have h1 : U.det * Uinv.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    have hUd : U.det ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hUid : Uinv.det ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have hv := D.v_mul U.det Uinv.det hUd hUid
    rw [h1, v_one'] at hv
    have a1 := (isInt_det' D U hU).resolve_left hUd
    have a2 := (isInt_det' D Uinv hUi).resolve_left hUid
    exact ⟨hUd, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨h1, h2⟩ := key A hA
    refine ⟨h1, ?_, ?_⟩
    · rw [h1]; exact mul_ne_zero (pow_ne_zero 2 hA) hGM
    · rw [h2]; ring
  · intro U Uinv hU hUi hUU
    obtain ⟨hUd, hv⟩ := unitv U Uinv hU hUi hUU
    refine ⟨hUd, hv, ?_⟩
    rw [(key U hUd).2, hv]; ring
  · intro A U Uinv V Vinv a hU hUi hUU hV hVi hVV hA
    obtain ⟨hUd, hvU⟩ := unitv U Uinv hU hUi hUU
    obtain ⟨hVd, hvV⟩ := unitv V Vinv hV hVi hVV
    have hdiag : (Matrix.diagonal (fun i => D.t ^ a i)).det = D.t ^ (∑ i, a i) := by
      rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    have ht : D.t ^ (∑ i, a i) ≠ 0 := pow_ne_zero _ D.t_ne_zero
    have hAd : A.det = U.det * D.t ^ (∑ i, a i) * V.det := by
      rw [hA, Matrix.det_mul, Matrix.det_mul, hdiag]
    have hA0 : A.det ≠ 0 := by
      rw [hAd]; exact mul_ne_zero (mul_ne_zero hUd ht) hVd
    refine ⟨hA0, ?_⟩
    rw [(key A hA0).2, hAd, D.v_mul _ _ (mul_ne_zero hUd ht) hVd, D.v_mul _ _ hUd ht,
      v_pow' D D.t_ne_zero, D.v_t, hvU, hvV]
    push_cast; ring
  · intro A B _ _; ring

theorem part2 : Part2 := by
  intro F _ D h2 hv2
  have ht := D.t_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, e⟩
      simp only [tr2, mul2, regElem, smul2, Mat2.mk.injEq]
      constructor
      · rintro ⟨htr, h1, h3, -, -⟩
        have he : e = -a := by linear_combination htr
        subst he
        have ha : (2 * a) * D.t ^ d = 0 := by linear_combination h3
        have ha0 : a = 0 := by
          rcases mul_eq_zero.1 ha with h | h
          · exact (mul_eq_zero.1 h).resolve_left h2
          · exact absurd h (pow_ne_zero d ht)
        subst ha0
        exact ⟨c, by ring, by linear_combination h1, by ring, by ring⟩
      · rintro ⟨k, rfl, rfl, rfl, rfl⟩
        exact ⟨by ring, by ring, by ring, by ring, by ring⟩
    · intro c
      have : -det2 (smul2 c (regElem D d)) = c ^ 2 * D.t ^ d := by
        simp only [det2, smul2, regElem]; ring
      rw [this]
      unfold isInt
      by_cases hc : c = 0
      · simp [hc]
      have hne : c ^ 2 * D.t ^ d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero d ht)
      rw [D.v_mul _ _ (pow_ne_zero 2 hc) (pow_ne_zero d ht), v_pow' D hc, v_pow' D ht, D.v_t]
      simp only [hne, hc, false_or]
      push_cast
      omega
    · intro c
      simp only [isIntMat2, smul2, regElem, mul_zero, mul_one]
      constructor
      · rintro ⟨-, -, h, -⟩; exact h
      · intro h
        exact ⟨Or.inl rfl, isInt_mul' D h (isInt_tpow D d), h, Or.inl rfl⟩
    · have hK1 : sl2Killing (regElem D d) (regElem D d) = 2 ^ 3 * D.t ^ d := by
        simp only [sl2Killing, tr2, mul2, regElem]; ring
      have hK2 : sl2Killing (smul2 (D.t ^ (d / 2))⁻¹ (regElem D d))
          (smul2 (D.t ^ (d / 2))⁻¹ (regElem D d)) =
          2 ^ 3 * D.t ^ d * ((D.t ^ (d / 2))⁻¹) ^ 2 := by
        simp only [sl2Killing, tr2, mul2, regElem, smul2]; ring
      have h8 : (2 : F) ^ 3 ≠ 0 := pow_ne_zero 3 h2
      have htd : D.t ^ d ≠ 0 := pow_ne_zero d ht
      have htm : (D.t ^ (d / 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht)
      have v1 : D.v (sl2Killing (regElem D d) (regElem D d)) = d := by
        rw [hK1, D.v_mul _ _ h8 htd, v_pow' D h2, v_pow' D ht, hv2, D.v_t]; ring
      have v2 : D.v (sl2Killing (smul2 (D.t ^ (d / 2))⁻¹ (regElem D d))
          (smul2 (D.t ^ (d / 2))⁻¹ (regElem D d))) = (d : ℤ) - 2 * ((d / 2 : ℕ) : ℤ) := by
        rw [hK2, D.v_mul _ _ (mul_ne_zero h8 htd) (pow_ne_zero 2 htm), D.v_mul _ _ h8 htd,
          v_pow' D h2, v_pow' D ht, hv2, D.v_t, v_pow' D htm, v_inv' D (pow_ne_zero _ ht),
          v_pow' D ht, D.v_t]
        push_cast; ring
      refine ⟨?_, ?_, v1, v2, ?_⟩
      · rw [hK1]; exact mul_ne_zero h8 htd
      · rw [hK2]; exact mul_ne_zero (mul_ne_zero h8 htd) (pow_ne_zero 2 htm)
      · rw [v1, v2]; ring
  · rintro d ⟨a, b, c, e⟩ hd
    simp only [det2, mul2, regElem, Mat2.mk.injEq]
    constructor
    · rintro ⟨hdet, h1, h3, -, -⟩
      have hb : b = c * D.t ^ d := by linear_combination h1
      have hae : (a - e) * D.t ^ d = 0 := by linear_combination h3
      have hae' : e = a := by
        rcases mul_eq_zero.1 hae with h | h
        · linear_combination -h
        · exact absurd h (pow_ne_zero d ht)
      rw [hb, hae'] at hdet
      exact ⟨a, c, ⟨rfl, hb, rfl, hae'⟩, by linear_combination hdet⟩
    · rintro ⟨x, z, ⟨rfl, rfl, rfl, rfl⟩, h⟩
      exact ⟨by linear_combination h, by ring, by ring, by ring, by ring⟩
  · intro m x z h
    have hk : D.t ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ ht
    have hvm1 : D.v (-1) = 0 := by rw [D.v_neg 1 one_ne_zero, v_one']
    have hx : x ≠ 0 := by
      intro hx0
      subst hx0
      have hz : z ≠ 0 := by rintro rfl; simp at h
      have hy : z ^ 2 * D.t ^ (2 * m + 1) = -1 := by linear_combination -h
      have := congrArg D.v hy
      rw [hvm1, D.v_mul _ _ (pow_ne_zero 2 hz) hk, v_pow' D hz, v_pow' D ht, D.v_t] at this
      push_cast at this
      omega
    have main : D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) := by
      by_cases hz : z = 0
      · subst hz
        have h1 : x ^ 2 = 1 := by linear_combination h
        have := congrArg D.v h1
        rw [v_pow' D hx, v_one'] at this
        exact ⟨by push_cast at this; omega, Or.inl rfl⟩
      · set y := z ^ 2 * D.t ^ (2 * m + 1) with hy
        have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz) hk
        have hw : D.v y = 2 * D.v z + 2 * m + 1 := by
          rw [hy, D.v_mul _ _ (pow_ne_zero 2 hz) hk, v_pow' D hz, v_pow' D ht, D.v_t]
          push_cast; ring
        have hX : D.v (x ^ 2) = 2 * D.v x := by rw [v_pow' D hx]; push_cast; ring
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
        have q1 : 1 + y = x ^ 2 := by linear_combination -h
        have q2 : x ^ 2 + -y = 1 := by linear_combination h
        have q3 : x ^ 2 + -1 = y := by linear_combination h
        have e1 := D.v_add_ge 1 y one_ne_zero hy0 (by rw [q1]; exact hx2)
        have e2 := D.v_add_ge (x ^ 2) (-y) hx2 (neg_ne_zero.2 hy0) (by rw [q2]; exact one_ne_zero)
        have e3 := D.v_add_ge (x ^ 2) (-1) hx2 (neg_ne_zero.2 one_ne_zero) (by rw [q3]; exact hy0)
        rw [q1] at e1
        rw [q2, D.v_neg y hy0] at e2
        rw [q3, hvm1] at e3
        rw [v_one', hX, hw, min_le_iff] at e1
        rw [v_one', hX, hw, min_le_iff] at e2
        rw [hX, hw, min_le_iff] at e3
        exact ⟨by omega, Or.inr (by omega)⟩
    refine ⟨hx, main.1, main.2, ?_⟩
    simp only [isIntMat2]
    constructor
    · rintro ⟨-, -, h, -⟩; exact h
    · intro hz
      exact ⟨isInt_of_v0 D main.1, isInt_mul' D hz (isInt_tpow D _), hz, isInt_of_v0 D main.1⟩
  · intro m x z h
    dsimp only
    have htm : D.t ^ m ≠ 0 := pow_ne_zero _ ht
    have hsq : D.t ^ (2 * m) = (D.t ^ m) ^ 2 := by rw [pow_mul']
    rw [hsq] at h ⊢
    have hprod : (x + z * D.t ^ m) * (x - z * D.t ^ m) = 1 := by linear_combination h
    have hlam : x + z * D.t ^ m ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    have hinv : x - z * D.t ^ m = (x + z * D.t ^ m)⁻¹ :=
      (inv_eq_of_mul_eq_one_right hprod).symm
    have hz' : (x + z * D.t ^ m - (x + z * D.t ^ m)⁻¹) / (2 * D.t ^ m) = z := by
      rw [← hinv]; field_simp; ring
    have hxe : x = (x + z * D.t ^ m + (x + z * D.t ^ m)⁻¹) / 2 := by
      rw [← hinv]; field_simp; ring
    refine ⟨hlam, hinv, hxe, by rw [← hinv]; field_simp; ring, ?_⟩
    rw [hz']
    simp only [isIntMat2]
    constructor
    · rintro ⟨hx, -, hz, -⟩
      have hl : isInt D (x + z * D.t ^ m) := isInt_add' D hx (isInt_mul' D hz (isInt_tpow D m))
      have hli : isInt D (x + z * D.t ^ m)⁻¹ := by
        rw [← hinv, sub_eq_add_neg]
        exact isInt_add' D hx (isInt_neg' D (isInt_mul' D hz (isInt_tpow D m)))
      have a1 := hl.resolve_left hlam
      have a2 := hli.resolve_left (inv_ne_zero hlam)
      rw [v_inv' D hlam] at a2
      exact ⟨by omega, hz⟩
    · rintro ⟨hvl, hz⟩
      have hxi : isInt D x := by
        rw [hxe, div_eq_mul_inv]
        refine isInt_mul' D (isInt_add' D (isInt_of_v0 D hvl) (isInt_of_v0 D ?_))
          (isInt_of_v0 D ?_)
        · rw [v_inv' D hlam, hvl]; simp
        · rw [v_inv' D h2, hv2]; simp
      exact ⟨hxi, isInt_mul' D hz ((intRing D).pow_mem (isInt_tpow D m) 2), hz, hxi⟩

end OMA.S_mo_278369

/-- Valuation bookkeeping: det multiplicativity for part 1 and explicit 2x2 algebra plus ultrametric case analysis for part 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_278369.main :=
  ⟨OMA.S_mo_278369.part1, OMA.S_mo_278369.part2⟩

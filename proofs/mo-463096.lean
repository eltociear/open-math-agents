import OMAStatements.S_mo_463096

namespace OMA.S_mo_463096

def Q (y S T P : ℝ) : ℝ := y ^ 2 * (S + 4) - y ^ 4 + P - 2 * y * T

lemma pair (ai aj ak al S T P : ℝ) (hi : Q ai S T P = 0) (hj : Q aj S T P = 0) (hne : ai ≠ aj)
    (hS : S = ai ^ 2 + aj ^ 2 + ak ^ 2 + al ^ 2) (hT : T = ai + aj + ak + al) :
    (ai + aj) * (2 + ak ^ 2 + al ^ 2) = 2 * (ak + al) := by
  unfold Q at hi hj
  have h : (ai - aj) * ((ai + aj) * (S + 4 - ai ^ 2 - aj ^ 2) - 2 * T) = 0 := by
    linear_combination hi - hj
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · subst hS hT
    linear_combination h

lemma mlem (ai aj ak al : ℝ) (hi : 0 < ai) (hj : 0 < aj) (hk : 0 < ak) (hl : 0 < al)
    (h1 : (ai + aj) * (2 + ak ^ 2 + al ^ 2) = 2 * (ak + al))
    (h2 : (ak + al) * (2 + ai ^ 2 + aj ^ 2) = 2 * (ai + aj)) : False := by
  nlinarith [mul_pos (add_pos hi hj) (add_pos (pow_pos hk 2) (pow_pos hl 2)),
    mul_pos (add_pos hk hl) (add_pos (pow_pos hi 2) (pow_pos hj 2))]

lemma finish (a b S T P : ℝ) (ha : 0 < a) (hb : 0 < b) (Ga : Q a S T P = 0) (Gb : Q b S T P = 0)
    (hS : S = 3 * a ^ 2 + b ^ 2) (hT : T = 3 * a + b) (hP : P = a ^ 6 * b ^ 2) :
    a = 1 ∧ b = 1 := by
  by_cases hab : a = b
  · subst hab
    unfold Q at Ga
    subst hS hT hP
    have h1 : a ^ 2 * ((a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4)) = 0 := by linear_combination Ga
    have ha2 : a ^ 2 ≠ 0 := by positivity
    have h2 : (a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h ha2
      · exact h
    have h3 : a ^ 4 + a ^ 2 + 4 ≠ 0 := by positivity
    have h4 : a ^ 2 = 1 := by
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact absurd h h3
    have : a = 1 := by nlinarith
    exact ⟨this, this⟩
  · exfalso
    have hR := pair a b a a S T P Ga Gb hab (by rw [hS]; ring) (by rw [hT]; ring)
    unfold Q at Gb
    subst hS hT hP
    have h1 : b * (b * (a ^ 6 + 3 * a ^ 2 + 2) - 6 * a) = 0 := by linear_combination Gb
    have h1' : b * (a ^ 6 + 3 * a ^ 2 + 2) = 6 * a := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · linarith
    have h2 : b * (1 + a ^ 2) = a * (1 - a ^ 2) := by linear_combination hR / 2
    have key : a * ((1 - a ^ 2) * (a ^ 6 + 3 * a ^ 2 + 2) - 6 * (1 + a ^ 2)) = 0 := by
      linear_combination (1 + a ^ 2) * h1' - (a ^ 6 + 3 * a ^ 2 + 2) * h2
    have key' : (1 - a ^ 2) * (a ^ 6 + 3 * a ^ 2 + 2) - 6 * (1 + a ^ 2) = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · linarith
      · exact h
    nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6, sq_nonneg (a ^ 2 - 1),
      mul_pos (pow_pos ha 2) (pow_pos ha 2)]

end OMA.S_mo_463096

set_option maxHeartbeats 1000000 in
open OMA.S_mo_463096 in
theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x₁ x₂ x₃ x₄
  constructor
  · rintro ⟨h1, h2, h3, h4, e1, e2, e3, e4⟩
    obtain ⟨a1, ha1, rfl⟩ : ∃ a, 0 < a ∧ x₁ = a ^ 2 :=
      ⟨Real.sqrt x₁, Real.sqrt_pos.2 h1, (Real.sq_sqrt h1.le).symm⟩
    obtain ⟨a2, ha2, rfl⟩ : ∃ a, 0 < a ∧ x₂ = a ^ 2 :=
      ⟨Real.sqrt x₂, Real.sqrt_pos.2 h2, (Real.sq_sqrt h2.le).symm⟩
    obtain ⟨a3, ha3, rfl⟩ : ∃ a, 0 < a ∧ x₃ = a ^ 2 :=
      ⟨Real.sqrt x₃, Real.sqrt_pos.2 h3, (Real.sq_sqrt h3.le).symm⟩
    obtain ⟨a4, ha4, rfl⟩ : ∃ a, 0 < a ∧ x₄ = a ^ 2 :=
      ⟨Real.sqrt x₄, Real.sqrt_pos.2 h4, (Real.sq_sqrt h4.le).symm⟩
    have hs : ∀ u v : ℝ, 0 < u → 0 < v → Real.sqrt (u ^ 2 * v ^ 2) = u * v := fun u v hu hv => by
      rw [show u ^ 2 * v ^ 2 = (u * v) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hcl : ∀ u v : ℝ, 0 < u → 0 < v → v ^ 2 / (u * v) * u = v := fun u v hu hv => by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    have hcr : ∀ u v : ℝ, 0 < u → 0 < v → v ^ 2 / (v * u) * u = v := fun u v hu hv => by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    rw [hs a1 a2 ha1 ha2, hs a1 a3 ha1 ha3, hs a1 a4 ha1 ha4] at e1
    rw [hs a1 a2 ha1 ha2, hs a2 a3 ha2 ha3, hs a2 a4 ha2 ha4] at e2
    rw [hs a1 a3 ha1 ha3, hs a2 a3 ha2 ha3, hs a3 a4 ha3 ha4] at e3
    rw [hs a1 a4 ha1 ha4, hs a2 a4 ha2 ha4, hs a3 a4 ha3 ha4] at e4
    have G1 : Q a1 (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) (a1 + a2 + a3 + a4)
        (a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2) = 0 := by
      unfold Q
      linear_combination a1 ^ 2 * e1 + 2 * a1 * hcl a1 a2 ha1 ha2 + 2 * a1 * hcl a1 a3 ha1 ha3
        + 2 * a1 * hcl a1 a4 ha1 ha4
    have G2 : Q a2 (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) (a1 + a2 + a3 + a4)
        (a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2) = 0 := by
      unfold Q
      linear_combination a2 ^ 2 * e2 + 2 * a2 * hcr a2 a1 ha2 ha1 + 2 * a2 * hcl a2 a3 ha2 ha3
        + 2 * a2 * hcl a2 a4 ha2 ha4
    have G3 : Q a3 (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) (a1 + a2 + a3 + a4)
        (a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2) = 0 := by
      unfold Q
      linear_combination a3 ^ 2 * e3 + 2 * a3 * hcr a3 a1 ha3 ha1 + 2 * a3 * hcr a3 a2 ha3 ha2
        + 2 * a3 * hcl a3 a4 ha3 ha4
    have G4 : Q a4 (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) (a1 + a2 + a3 + a4)
        (a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2) = 0 := by
      unfold Q
      linear_combination a4 ^ 2 * e4 + 2 * a4 * hcr a4 a1 ha4 ha1 + 2 * a4 * hcr a4 a2 ha4 ha2
        + 2 * a4 * hcr a4 a3 ha4 ha3
    have M1 : a1 = a2 ∨ a3 = a4 := by
      by_contra h
      push_neg at h
      exact mlem a1 a2 a3 a4 ha1 ha2 ha3 ha4
        (pair a1 a2 a3 a4 _ _ _ G1 G2 h.1 (by ring) (by ring))
        (pair a3 a4 a1 a2 _ _ _ G3 G4 h.2 (by ring) (by ring))
    have M2 : a1 = a3 ∨ a2 = a4 := by
      by_contra h
      push_neg at h
      exact mlem a1 a3 a2 a4 ha1 ha3 ha2 ha4
        (pair a1 a3 a2 a4 _ _ _ G1 G3 h.1 (by ring) (by ring))
        (pair a2 a4 a1 a3 _ _ _ G2 G4 h.2 (by ring) (by ring))
    have M3 : a1 = a4 ∨ a2 = a3 := by
      by_contra h
      push_neg at h
      exact mlem a1 a4 a2 a3 ha1 ha4 ha2 ha3
        (pair a1 a4 a2 a3 _ _ _ G1 G4 h.1 (by ring) (by ring))
        (pair a2 a3 a1 a4 _ _ _ G2 G3 h.2 (by ring) (by ring))
    rcases M1 with h | h <;> rcases M2 with h' | h' <;> rcases M3 with h'' | h'' <;>
      first
      | (have e2 : a2 = a1 := (by linarith)
         have e3 : a3 = a1 := (by linarith)
         obtain ⟨hr, ho⟩ := finish a1 a4 _ _ _ ha1 ha4 G1 G4 (by rw [e2, e3]; ring)
           (by rw [e2, e3]; ring) (by rw [e2, e3]; ring)
         rw [e2, e3, hr, ho]; norm_num)
      | (have e2 : a2 = a1 := (by linarith)
         have e4 : a4 = a1 := (by linarith)
         obtain ⟨hr, ho⟩ := finish a1 a3 _ _ _ ha1 ha3 G1 G3 (by rw [e2, e4]; ring)
           (by rw [e2, e4]; ring) (by rw [e2, e4]; ring)
         rw [e2, e4, hr, ho]; norm_num)
      | (have e3 : a3 = a1 := (by linarith)
         have e4 : a4 = a1 := (by linarith)
         obtain ⟨hr, ho⟩ := finish a1 a2 _ _ _ ha1 ha2 G1 G2 (by rw [e3, e4]; ring)
           (by rw [e3, e4]; ring) (by rw [e3, e4]; ring)
         rw [e3, e4, hr, ho]; norm_num)
      | (have e3 : a3 = a2 := (by linarith)
         have e4 : a4 = a2 := (by linarith)
         obtain ⟨hr, ho⟩ := finish a2 a1 _ _ _ ha2 ha1 G2 G1 (by rw [e3, e4]; ring)
           (by rw [e3, e4]; ring) (by rw [e3, e4]; ring)
         rw [e3, e4, hr, ho]; norm_num)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

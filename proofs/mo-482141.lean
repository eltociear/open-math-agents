import OMAStatements.S_mo_482141

namespace OMA.P_mo_482141
open OMA.S_mo_482141

theorem p3 (α : ℂ) (hα : α ^ 4 = -1) (c k t : ℂ) (ht : t ^ 2 * (k ^ 2 - 1) = k ^ 2) :
    octic c k = (k ^ 2 - 1) ^ 4 *
      (hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t)) := by
  have hq : hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t) =
      16 * (t ^ 2 + 1) ^ 4 + c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2 := by
    unfold hermiteQuartic
    linear_combination (-c ^ 4 * t ^ 2 * (t ^ 2 - 1) ^ 2) * hα
  rw [hq]
  unfold octic
  linear_combination (-(16 * (((k^2-1)*t^2+(k^2-1))^3 + ((k^2-1)*t^2+(k^2-1))^2*(k^2+(k^2-1))
      + ((k^2-1)*t^2+(k^2-1))*(k^2+(k^2-1))^2 + (k^2+(k^2-1))^3)
      + c^4*(k^2-1)*(((k^2-1)*t^2)^2 + ((k^2-1)*t^2)*k^2 + k^4
        - 2*(k^2-1)*(((k^2-1)*t^2) + k^2) + (k^2-1)^2))) * ht

end OMA.P_mo_482141

open OMA.S_mo_482141 in
/-- Direct algebra: the octic factors as (k²-1)⁴ q(t) q(-t) on the curve t²(k²-1)=k², and k²=1 gives octic = 16. -/
theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  intro α hα
  refine ⟨?_, ?_, OMA.P_mo_482141.p3 α hα, ?_⟩
  · intro a b d k hd hk h2 h3
    have h4 : 1 / d ^ 8 * d ^ 8 = 1 := by field_simp
    linear_combination (-(b^8+1)) * hk + (-(b^8+1)) * h2 + (-(d^8)) * h3 + h4
  · intro c y
    linear_combination (-(5*y+c)*α) * hα
  · intro c k
    constructor
    · intro h
      by_cases hk1 : k ^ 2 = 1
      · exfalso
        have : octic c k = 16 := by
          unfold octic
          rw [show k^8 = (k^2)^4 by ring, show k^6 = (k^2)^3 by ring,
            show k^4 = (k^2)^2 by ring, hk1]; ring
        rw [this] at h; norm_num at h
      · have hm : k ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hk1
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (k ^ 2 / (k ^ 2 - 1))
        have ht' : t ^ 2 * (k ^ 2 - 1) = k ^ 2 := by
          rw [pow_two, ← ht]; field_simp
        have := OMA.P_mo_482141.p3 α hα c k t ht'
        rw [h] at this
        rcases mul_eq_zero.mp this.symm with h0 | h0
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hm
        rcases mul_eq_zero.mp h0 with h0 | h0
        · exact ⟨t, ht', h0⟩
        · exact ⟨-t, by rw [neg_sq]; exact ht', h0⟩
    · rintro ⟨t, ht, hq⟩
      rw [OMA.P_mo_482141.p3 α hα c k t ht, hq]; ring

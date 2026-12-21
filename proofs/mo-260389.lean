import OMAStatements.S_mo_260389
namespace OMA.P_mo_260389
open OMA.S_mo_260389 ComplexConjugate

theorem cover_eq (p q : Plane) (h : cover p = cover q) : p = q ∨ p = -q := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  simp only [cover, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hneg : ((u, v) : Plane) = -(u', v') ↔ u = -u' ∧ v = -v' := by
    simp [Prod.ext_iff]
  have hpos : ((u, v) : Plane) = (u', v') ↔ u = u' ∧ v = v' := by
    simp [Prod.ext_iff]
  rw [hneg, hpos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with hu | hu
  · by_cases h0 : u' = 0
    · subst hu; subst h0
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with hv | hv
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨by simp, hv⟩
    · subst hu
      exact Or.inl ⟨rfl, mul_left_cancel₀ h0 h3⟩
  · by_cases h0 : u' = 0
    · subst h0
      simp only [neg_zero] at hu
      subst hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with hv | hv
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨by simp, hv⟩
    · subst hu
      refine Or.inr ⟨rfl, ?_⟩
      apply mul_left_cancel₀ h0
      linear_combination -h3

theorem range_cover (q : Space) : q ∈ Set.range cover ↔ q.1 * q.2.1 = q.2.2 ^ 2 := by
  obtain ⟨a, b, c⟩ := q
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    simp only [cover, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ring
  · intro h
    simp only at h
    by_cases ha : a = 0
    · subst ha
      have hc : c = 0 := by
        have : c ^ 2 = 0 := by rw [← h]; ring
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      subst hc
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 2)
      exact ⟨(0, v), by simp [cover, hv]⟩
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
      have hu0 : u ≠ 0 := by rintro rfl; apply ha; rw [← hu]; ring
      refine ⟨(u, c / u), ?_⟩
      simp only [cover, Prod.mk.injEq]
      refine ⟨hu, ?_, ?_⟩
      · field_simp
        rw [hu, h]
      · field_simp

noncomputable def r (p : Plane) : ℂ := p.1 - conj p.2
def s (z : ℂ) : Plane := (z, 0)
noncomputable def H (q : ℝ × Plane) : Plane :=
  (q.2.1 - (q.1 : ℂ) * conj q.2.2, (1 - (q.1 : ℂ)) * q.2.2)
noncomputable def J (q : ℝ × ℂ) : ℂ := Complex.exp (((Real.pi * q.1 : ℝ) : ℂ) * Complex.I) * q.2

theorem r_le (p : Plane) : Complex.normSq (r p) ≤ 2 * size p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp [r, size, Complex.normSq_apply]
  nlinarith [sq_nonneg (a + c), sq_nonneg (b - d)]

theorem size_le (p : Plane) (hp : inside p) : size p ≤ Complex.normSq (r p) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp [r, size, inside, Complex.normSq_apply] at hp ⊢
  nlinarith

end OMA.P_mo_260389

open OMA.S_mo_260389 OMA.P_mo_260389 ComplexConjugate in
/-- Algebra of the cone and conormals by direct computation; the retraction is r(u,v)=u-conj v
with section z ↦ (z,0), straight-line homotopy (u - t conj v, (1-t) v), and J = rotation by e^{iπt}. -/
theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  refine ⟨range_cover, ?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · exact cover_eq p q
    · rintro (rfl | rfl)
      · rfl
      · simp [cover]
  · rintro ⟨u, v⟩ hp ⟨a, b, c⟩ ⟨h1, h2⟩
    simp only [disc]
    have e1 : (4 * a * b - c ^ 2) * u = 0 := by linear_combination 2 * b * h1 - c * h2
    have e2 : (4 * a * b - c ^ 2) * v = 0 := by linear_combination 2 * a * h2 - c * h1
    by_contra hne
    apply hp
    simp only [Prod.mk_eq_zero]
    exact ⟨(mul_eq_zero.1 e1).resolve_left hne, (mul_eq_zero.1 e2).resolve_left hne⟩
  · simp [disc, dc]
  · refine ⟨r, s, H, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold r; fun_prop
    · unfold s; fun_prop
    · unfold H; fun_prop
    · unfold J; fun_prop
    · intro z
      refine ⟨?_, by simp [r, s], by simp [s]⟩
      simp [inside, s]
    · intro p
      refine ⟨?_, ?_, ?_⟩
      · simp [r]; ring
      · simp [H]
      · simp [H, r, s]
    · intro t ht p hp
      obtain ⟨ht0, ht1⟩ := ht
      have hr : r (H (t, p)) = r p := by
        simp [H, r]; ring
      refine ⟨?_, ?_, hr, size_le p hp, ?_⟩
      · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
        simp [inside, H] at hp ⊢
        have h1 : 0 ≤ 1 - t := by linarith
        nlinarith [mul_nonneg h1 ht0, mul_nonneg (mul_nonneg h1 ht0) (add_nonneg (sq_nonneg c) (sq_nonneg d)),
          mul_nonneg h1 (sub_nonneg.2 hp), sq_nonneg c, sq_nonneg d]
      · simp [H]; ring
      · rw [← hr]; exact r_le _
    · intro z
      refine ⟨by simp [J], ?_, ?_⟩
      · simp [J, Complex.exp_pi_mul_I]
      · intro t
        simp only [J, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

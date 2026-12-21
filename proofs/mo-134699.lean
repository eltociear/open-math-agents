import OMAStatements.S_mo_134699
namespace OMA.P_mo_134699
open OMA.S_mo_134699

theorem key {K ι : Type} [Field K] [Fintype ι] {x d : ι → K} {P : ι → ι → K}
    (h : equations x d P) (i j k : ι) : P i j * x k = x i * P k j - x j * P k i := by
  obtain ⟨_, hanti, hpl, _⟩ := h
  linear_combination hpl i j k - x i * hanti k j + x j * hanti k i

theorem key' {K ι : Type} [Field K] [Fintype ι] {x d : ι → K} {P : ι → ι → K}
    (h : equations x d P) (i j k : ι) (hk : x k ≠ 0) :
    P i j = x i * (P k j / x k) - x j * (P k i / x k) := by
  have := key h i j k
  field_simp
  linear_combination this

theorem sumz {K ι : Type} [Field K] [Fintype ι] {x d : ι → K} {P : ι → ι → K}
    (h : equations x d P) (k : ι) (c : K) : ∑ j, d j * (P k j / c) = 0 := by
  obtain ⟨_, _, _, hs⟩ := h
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, hs k, zero_div]

def eqSub (x d : ι → K) [Field K] [Fintype ι] : Submodule K (ι → ι → K) where
  carrier := {P | equations x d P}
  zero_mem' := by simp [equations]
  add_mem' := by
    rintro P Q ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    refine ⟨fun i => by simp [a1 i, b1 i], fun i j => by simp [a2 i j, b2 i j]; ring,
      fun i j k => by simp only [Pi.add_apply]; linear_combination a3 i j k + b3 i j k,
      fun i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, a4 i, b4 i, add_zero]⟩
  smul_mem' := by
    rintro r P ⟨a1, a2, a3, a4⟩
    refine ⟨fun i => by simp [a1 i], fun i j => by simp [a2 i j],
      fun i j k => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * a3 i j k,
      fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ j, d j * (r * P i j) = r * ∑ j, d j * P i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, a4 i, mul_zero]

noncomputable def quadL [Field K] [Fintype ι] (x : ι → K) : Coeff ι K →ₗ[K] (ι → ι → K) where
  toFun c := quad x c
  map_add' c c' := by
    funext i j
    simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext i j
    simp only [quad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end OMA.P_mo_134699

/-- With x k ≠ 0 the Plücker-type equations force P = x ∧ v for v = P k · / x k (and conversely by tangency); the remaining identities are algebra; the solution set in c is a linear subspace of a finite-dimensional space, parametrised by a basis. -/
theorem OMA.solution : type_of% @OMA.S_mo_134699.main := by
  intro K ι _ _
  refine ⟨?_, ?_⟩
  · intro x d hdx k hk
    refine ⟨fun P => ⟨fun h => ?_, ?_⟩, fun v u => ⟨fun h => ?_, ?_⟩, fun P h => ?_⟩
    · refine ⟨fun j => P k j / x k, OMA.P_mo_134699.sumz h k _, ?_⟩
      funext i j
      simp only [OMA.S_mo_134699.wedge]
      exact OMA.P_mo_134699.key' h i j k hk
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => by simp [OMA.S_mo_134699.wedge],
        fun i j => by simp [OMA.S_mo_134699.wedge],
        fun i j k => by simp [OMA.S_mo_134699.wedge]; ring, fun i => ?_⟩
      have e : ∑ j, d j * OMA.S_mo_134699.wedge x v i j =
          x i * (∑ j, d j * v j) - v i * ∑ j, d j * x j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by simp [OMA.S_mo_134699.wedge]; ring)
      rw [e]
      simp only [OMA.S_mo_134699.tangent] at hv hdx
      rw [hv, hdx]; ring
    · refine ⟨(v k - u k) / x k, fun j => ?_⟩
      have := congrFun (congrFun h k) j
      simp only [OMA.S_mo_134699.wedge] at this
      field_simp
      linear_combination this
    · rintro ⟨r, hr⟩
      funext i j
      simp only [OMA.S_mo_134699.wedge, hr]
      ring
    · have h3 : ∀ i j, P i j = x k * (x i * OMA.S_mo_134699.chart x P k j -
          x j * OMA.S_mo_134699.chart x P k i) := by
        intro i j
        have := OMA.P_mo_134699.key' h i j k hk
        simp only [OMA.S_mo_134699.chart]
        rw [this]
        field_simp
      refine ⟨OMA.P_mo_134699.sumz h k _, by simp [OMA.S_mo_134699.chart, h.1 k], h3,
        fun i j hi => ?_⟩
      simp only [OMA.S_mo_134699.chart] at h3 ⊢
      rw [← h3 i j]
  · intro S x d
    let Sp : Submodule K (OMA.S_mo_134699.Coeff ι K) :=
      ⨅ s, (OMA.P_mo_134699.eqSub (x s) (d s)).comap (OMA.P_mo_134699.quadL (x s))
    have hmem : ∀ c, c ∈ Sp ↔ ∀ s, OMA.S_mo_134699.equations (x s) (d s)
        (OMA.S_mo_134699.quad (x s) c) := by
      intro c
      simp only [Sp, Submodule.mem_iInf, Submodule.mem_comap]
      rfl
    let bs := Module.finBasis K Sp
    refine ⟨Module.finrank K Sp, Sp.subtype ∘ₗ bs.equivFun.symm.toLinearMap, fun c => ?_⟩
    rw [← hmem]
    constructor
    · intro hc
      exact ⟨bs.equivFun ⟨c, hc⟩, by simp⟩
    · rintro ⟨a, rfl⟩
      exact (bs.equivFun.symm a).2

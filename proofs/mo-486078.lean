import OMAStatements.S_mo_486078
import Mathlib

namespace OMA.P_mo_486078

open OMA.S_mo_486078

/-- The real line mapped into the first circle factor. -/
noncomputable def ι (x : ℝ) : AddCircle (1:ℝ) × AddCircle (1:ℝ) := ((x : AddCircle (1:ℝ)), 0)

lemma cont : Continuous ι := (AddCircle.continuous_mk' (1:ℝ)).prodMk continuous_const

lemma mem_iff (x : ℝ) : ι x ∈ torsionLocus ↔ ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, (m:ℝ) = n * x := by
  constructor
  · rintro ⟨n, hn, h⟩
    have h1 : (n • (x : AddCircle (1:ℝ))) = 0 := congrArg Prod.fst h
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    exact ⟨n, hn, m, by simpa using hm⟩
  · rintro ⟨n, hn, m, hm⟩
    refine ⟨n, hn, Prod.ext ?_ ?_⟩
    · show n • (x : AddCircle (1:ℝ)) = 0
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      exact ⟨m, by simpa using hm⟩
    · show n • (0 : AddCircle (1:ℝ)) = 0
      simp

lemma hrat (q : ℚ) : ι (q:ℝ) ∈ torsionLocus := by
  rw [mem_iff]
  refine ⟨q.den, q.den_pos, q.num, ?_⟩
  have := Rat.den_mul_eq_num q
  exact_mod_cast this.symm

lemma hirr (x : ℝ) (hx : Irrational x) : ι x ∉ torsionLocus := by
  rw [mem_iff]
  rintro ⟨n, hn, m, hm⟩
  apply hx
  refine ⟨(m : ℚ) / n, ?_⟩
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [hm]
  field_simp

lemma notOpen : ¬ IsOpen torsionLocus := by
  intro ho
  have ho' : IsOpen (ι ⁻¹' torsionLocus) := ho.preimage cont
  have h0 : (0:ℝ) ∈ ι ⁻¹' torsionLocus := by
    have := hrat 0
    rwa [Rat.cast_zero] at this
  obtain ⟨x, hx1, hx2⟩ := dense_irrational.inter_open_nonempty _ ho' ⟨0, h0⟩
  exact hirr x hx2 hx1

lemma notClosed : ¬ IsClosed torsionLocus := by
  intro hc
  have hc' : IsClosed (ι ⁻¹' torsionLocus) := hc.preimage cont
  have hd : Dense (ι ⁻¹' torsionLocus) :=
    Dense.mono (by rintro _ ⟨q, rfl⟩; exact hrat q) Rat.denseRange_cast
  have hu : ι ⁻¹' torsionLocus = Set.univ := by
    rw [← hc'.closure_eq]; exact hd.closure_eq
  have : Real.sqrt 2 ∈ ι ⁻¹' torsionLocus := by rw [hu]; trivial
  exact hirr _ irrational_sqrt_two this

end OMA.P_mo_486078

open OMA.S_mo_486078 OMA.P_mo_486078 in
/-- Pulled back along x ↦ (x, 0) the torsion locus is ℚ ⊂ ℝ, which is neither open nor closed; finite or cofinite sets would be closed or open. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486078.main) := by
  intro h
  rcases h with h | h | h | h
  · exact notOpen h
  · exact notClosed h
  · exact notClosed h.isClosed
  · exact notOpen (by have := h.isClosed; rwa [isClosed_compl_iff] at this)

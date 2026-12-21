import OMAStatements.S_mo_321695
import Mathlib

open Matrix OMA.S_mo_321695

namespace OMA.P_mo_321695

/-- Reduction mod `2`. -/
noncomputable def red : SL2Zp 2 →* SpecialLinearGroup (Fin 2) (ZMod 2) :=
  SpecialLinearGroup.map (PadicInt.toZMod (p := 2))

/-- An element of order three of `SL(2, 𝔽₂)`. -/
def σ : SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨!![0, 1; 1, 1], by rw [Matrix.det_fin_two_of]; decide⟩

/-- The index two subgroup of `SL(2, ℤ₂)`: elements whose reduction commutes with `σ`. -/
noncomputable def K0 : Subgroup (SL2Zp 2) := (Subgroup.centralizer {σ}).comap red

lemma red_apply (k : SL2Zp 2) (i j : Fin 2) : (red k).1 i j = PadicInt.toZMod (k.1 i j) := rfl

lemma mem_K0_iff (k : SL2Zp 2) : k ∈ K0 ↔ σ * red k = red k * σ := by
  simp [K0, Subgroup.mem_centralizer_iff]

lemma entry (A B : SpecialLinearGroup (Fin 2) (ZMod 2)) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  show (A.1 * B.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma comm_iff (m : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    σ * m = m * σ ↔ (m.1 0 1 = m.1 1 0 ∧ m.1 1 1 = m.1 0 0 + m.1 0 1) := by
  constructor
  · intro h
    have h00 : (σ * m).1 0 0 = (m * σ).1 0 0 := by rw [h]
    have h01 : (σ * m).1 0 1 = (m * σ).1 0 1 := by rw [h]
    rw [entry, entry] at h00 h01
    simp [σ] at h00 h01
    exact ⟨h00.symm, h01⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      (show (σ * m).1 _ _ = (m * σ).1 _ _; rw [entry, entry]; simp [σ, h1, h2])

/-- Build an element of `SL(2, ℤ₂)` from its entries. -/
def mk (a b c d : ℤ_[2]) (h : a * d - b * c = 1) : SL2Zp 2 :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

lemma mk_mem (a b c d : ℤ_[2]) (h : a * d - b * c = 1)
    (h1 : PadicInt.toZMod b = PadicInt.toZMod c)
    (h2 : PadicInt.toZMod d = PadicInt.toZMod a + PadicInt.toZMod b) : mk a b c d h ∈ K0 := by
  rw [mem_K0_iff, comm_iff]
  exact ⟨h1, h2⟩

lemma mul_entry (g : G 2) (k : SL2Zp 2) :
    (g * incl 2 k).1 1 0 = g.1 1 0 * ((k.1 0 0 : ℤ_[2]) : ℚ_[2]) + g.1 1 1 * ((k.1 1 0 : ℤ_[2]) : ℚ_[2]) := by
  show ((g.1 * (incl 2 k).1) 1 0) = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

lemma tz_zero (y : ℤ_[2]) (h : ‖y‖ < 1) : PadicInt.toZMod y = 0 := by
  have h1 : y ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact h
  exact h1

lemma tz_one (y : ℤ_[2]) (h : ‖y‖ = 1) : PadicInt.toZMod y = 1 := by
  have h1 : PadicInt.toZMod y ≠ 0 := by
    intro h0
    have h2 : y ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h0
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h2
    rw [h] at h2
    exact lt_irrefl _ h2
  have h3 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h3 _ h1

lemma exists_k (g : G 2) : ∃ k ∈ K0, g * incl 2 k ∈ Borel 2 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  rcases lt_trichotomy ‖g.1 1 0‖ ‖g.1 1 1‖ with hlt | heq | hgt
  · have hd : g.1 1 1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      exact absurd hlt (not_lt.2 (norm_nonneg _))
    have hd' : 0 < ‖g.1 1 1‖ := norm_pos_iff.2 hd
    have hy : ‖-(g.1 1 0) / g.1 1 1‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one hd']
      exact hlt
    obtain ⟨y, hyc⟩ : ∃ y : ℤ_[2], (y : ℚ_[2]) = -(g.1 1 0) / g.1 1 1 := ⟨⟨_, hy.le⟩, rfl⟩
    have hyn : ‖y‖ < 1 := by
      rw [PadicInt.norm_def, hyc]
      exact hy
    refine ⟨mk 1 0 y 1 (by ring), ?_, ?_⟩
    · apply mk_mem
      · rw [map_zero, tz_zero y hyn]
      · simp
    · show (g * incl 2 _).1 1 0 = 0
      rw [mul_entry]
      show g.1 1 0 * ((1 : ℤ_[2]) : ℚ_[2]) + g.1 1 1 * (y : ℚ_[2]) = 0
      have e : g.1 1 1 * (-(g.1 1 0) / g.1 1 1) = -(g.1 1 0) := by
        field_simp
      rw [PadicInt.coe_one, hyc, e]
      ring
  · have hc : g.1 1 0 ≠ 0 := by
      intro h0
      have hd0 : g.1 1 1 = 0 := by
        rw [h0, norm_zero] at heq
        exact norm_eq_zero.1 heq.symm
      rw [h0, hd0] at hdet
      simp at hdet
    have hd : g.1 1 1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heq
      exact hc (norm_eq_zero.1 heq)
    have hd' : ‖g.1 1 1‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have hy : ‖-(g.1 1 0) / g.1 1 1‖ = 1 := by
      rw [norm_div, norm_neg, heq, div_self hd']
    have ht : ‖g.1 1 1 / g.1 1 0‖ = 1 := by
      rw [norm_div, heq, div_self hd']
    obtain ⟨y, hyc⟩ : ∃ y : ℤ_[2], (y : ℚ_[2]) = -(g.1 1 0) / g.1 1 1 := ⟨⟨_, hy.le⟩, rfl⟩
    obtain ⟨t, htc⟩ : ∃ t : ℤ_[2], (t : ℚ_[2]) = g.1 1 1 / g.1 1 0 := ⟨⟨_, ht.le⟩, rfl⟩
    have hyn : ‖y‖ = 1 := by
      rw [PadicInt.norm_def, hyc]
      exact hy
    have htn : ‖t‖ = 1 := by
      rw [PadicInt.norm_def, htc]
      exact ht
    have hty : t * y = -1 := by
      apply Subtype.ext
      rw [PadicInt.coe_mul, htc, hyc, PadicInt.coe_neg, PadicInt.coe_one]
      field_simp
    refine ⟨mk 1 t y 0 (by rw [hty]; ring), ?_, ?_⟩
    · apply mk_mem
      · rw [tz_one t htn, tz_one y hyn]
      · rw [tz_one t htn, map_zero, map_one]
        decide
    · show (g * incl 2 _).1 1 0 = 0
      rw [mul_entry]
      show g.1 1 0 * ((1 : ℤ_[2]) : ℚ_[2]) + g.1 1 1 * (y : ℚ_[2]) = 0
      have e : g.1 1 1 * (-(g.1 1 0) / g.1 1 1) = -(g.1 1 0) := by
        field_simp
      rw [PadicInt.coe_one, hyc, e]
      ring
  · have hc : g.1 1 0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      exact absurd hgt (not_lt.2 (norm_nonneg _))
    have hc' : 0 < ‖g.1 1 0‖ := norm_pos_iff.2 hc
    have hx : ‖-(g.1 1 1) / g.1 1 0‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one hc']
      exact hgt
    obtain ⟨x, hxc⟩ : ∃ x : ℤ_[2], (x : ℚ_[2]) = -(g.1 1 1) / g.1 1 0 := ⟨⟨_, hx.le⟩, rfl⟩
    have hxn : ‖x‖ < 1 := by
      rw [PadicInt.norm_def, hxc]
      exact hx
    have hx0 := tz_zero x hxn
    refine ⟨mk x (x - 1) 1 1 (by ring), ?_, ?_⟩
    · apply mk_mem
      · rw [map_sub, hx0, map_one]
        decide
      · rw [map_sub, hx0, map_one]
        decide
    · show (g * incl 2 _).1 1 0 = 0
      rw [mul_entry]
      show g.1 1 0 * (x : ℚ_[2]) + g.1 1 1 * ((1 : ℤ_[2]) : ℚ_[2]) = 0
      have e : g.1 1 0 * (-(g.1 1 1) / g.1 1 0) = -(g.1 1 1) := by
        field_simp
      rw [PadicInt.coe_one, hxc, e]
      ring

/-- The representation restricted to `K0`. -/
noncomputable abbrev rho : Representation ℂ K0 (V 2 1) :=
  (pi 2 1).comp ((incl 2).comp K0.subtype)

lemma inv_zero (f : Representation.invariants rho) (h1 : f.1.1 1 = 0) : f = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨k, hk, hb⟩ := exists_k g
  have hinv := (Representation.mem_invariants rho f.1).1 f.2 ⟨k, hk⟩
  have e1 : f.1.1 (g * incl 2 k) = f.1.1 g := congrFun (congrArg Subtype.val hinv) g
  have hV : IsLocallyConstant f.1.1 ∧
      ∀ b ∈ Borel 2, ∀ g : G 2, f.1.1 (b * g) = chi 2 1 b * f.1.1 g := f.1.2
  have e2 := hV.2 (g * incl 2 k) hb 1
  rw [mul_one] at e2
  show f.1.1 g = 0
  rw [← e1, e2, h1, mul_zero]

lemma rank_le : Module.rank ℂ (Representation.invariants rho) ≤ 1 := by
  have hinj : Function.Injective
      ((LinearMap.proj 1 : (G 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (V 2 1).subtype ∘ₗ
        (Representation.invariants rho).subtype) :=
    (injective_iff_map_eq_zero _).2 fun f hf => inv_zero f hf
  have h := LinearMap.rank_le_of_injective _ hinj
  rw [Module.rank_self] at h
  exact h

lemma u_notMem : mk 1 1 0 1 (by ring) ∉ K0 := by
  intro h
  rw [mem_K0_iff, comm_iff] at h
  have h1 : PadicInt.toZMod (1 : ℤ_[2]) = PadicInt.toZMod (0 : ℤ_[2]) := h.1
  rw [map_one, map_zero] at h1
  exact absurd h1 (by decide)

lemma finiteIndex_K0 : K0.FiniteIndex := by
  have : Finite (SpecialLinearGroup (Fin 2) (ZMod 2)) :=
    Finite.of_injective (fun m => m.1) Subtype.val_injective
  have : red.ker.FiniteIndex := inferInstance
  refine Subgroup.finiteIndex_of_le (H := red.ker) ?_
  intro k hk
  rw [mem_K0_iff, MonoidHom.mem_ker.1 hk]
  simp

end OMA.P_mo_321695

/-- For `p = 2`, `z = 1` and the index two subgroup `K₀` of `SL(2, ℤ₂)` (reductions commuting with an
element of order three), `SL(2, ℚ₂) = B · K₀`, so a `K₀`-invariant vector is determined by its value
at `1` and the space of invariants has dimension at most `1 ≠ 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321695.main) := by
  intro h
  have h1 := h 2 1 (Or.inl ⟨by simp, by norm_num⟩) OMA.P_mo_321695.K0
    OMA.P_mo_321695.finiteIndex_K0
  have h2 := OMA.P_mo_321695.rank_le
  rw [h1] at h2
  have h3 : OMA.P_mo_321695.K0.index ≤ 1 := by exact_mod_cast h2
  have h4 : OMA.P_mo_321695.K0.index ≠ 0 := OMA.P_mo_321695.finiteIndex_K0.index_ne_zero
  have h5 : OMA.P_mo_321695.K0.index ≠ 1 := fun e =>
    OMA.P_mo_321695.u_notMem (by rw [Subgroup.index_eq_one.1 e]; trivial)
  omega

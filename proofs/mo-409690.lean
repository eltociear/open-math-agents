import OMAStatements.S_mo_409690
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

namespace OMA.P_mo_409690
open OMA.S_mo_409690

instance factQ : Fact ((0:ℚ) < 1) := ⟨one_pos⟩

theorem ext_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] (i : A →+ B)
    (hi : Function.Injective i) (g : A →+ QModZ) : ∃ h : B →+ QModZ, h.comp i = g :=
  (Module.Baer.of_divisible QModZ).extension_property_addMonoidHom i hi g

theorem cont_of_open_ker {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (ψ : P →+ QModZ) (h : IsOpen (ψ.ker : Set P)) :
    @Continuous P QModZ _ ⊥ ψ := by
  rw [@continuous_def P QModZ _ ⊥]
  intro s _
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ho : IsOpen ((fun y => y - x) ⁻¹' (ψ.ker : Set P)) :=
    (continuous_sub_right x).isOpen_preimage _ h
  refine Filter.mem_of_superset (ho.mem_nhds (by simp)) ?_
  intro y hy
  simp only [Set.mem_preimage, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub,
    sub_eq_zero] at hy
  show ψ y ∈ s
  rw [hy]; exact hx

theorem exists_open_sep {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [T2Space P]
    (hP : HasCompactOpenProfiniteSubgroup P) (R : AddSubgroup P) [DiscreteTopology R] :
    ∃ W : AddSubgroup P, IsOpen (W : Set P) ∧ ∀ y ∈ W, y ∈ R → y = 0 := by
  obtain ⟨U, hUo, hUc, hsep⟩ := hP
  have hRc : IsClosed (R : Set P) := AddSubgroup.isClosed_of_discrete
  have hFc : IsCompact ((U : Set P) ∩ R) := hUc.inter_right hRc
  have hFd : IsDiscrete ((U : Set P) ∩ R) :=
    (isDiscrete_iff_discreteTopology.mpr ‹_›).mono Set.inter_subset_right
  have hF : ((U : Set P) ∩ R).Finite := hFc.finite hFd
  choose V hVo hxV using hsep
  let S : Set P := {y | y ∈ U ∧ y ∈ R ∧ y ≠ 0}
  have hS : S.Finite := hF.subset fun y hy => ⟨hy.1, hy.2.1⟩
  have : Finite S := hS.to_subtype
  let W : AddSubgroup P := U ⊓ ⨅ x : S, V x.1 x.2.1 x.2.2.2
  refine ⟨W, ?_, ?_⟩
  · rw [AddSubgroup.coe_inf, AddSubgroup.coe_iInf]
    exact hUo.inter (isOpen_iInter_of_finite fun x => hVo _ _ _)
  · intro y hyW hyR
    by_contra hy0
    have hyU : y ∈ U := (AddSubgroup.mem_inf.mp hyW).1
    have hyS : y ∈ S := ⟨hyU, hyR, hy0⟩
    have := (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_inf.mp hyW).2) ⟨y, hyS⟩
    exact hxV y hyU hy0 this

end OMA.P_mo_409690

open OMA.P_mo_409690

/-- Q/Z is divisible hence injective; the discrete image meets a small open subgroup trivially,
so characters extend continuously through the discrete quotient; torsion forces open kernels. -/
theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  intro H P _ _ _ _ _ hP f hdisc
  have restr : ∀ χ : f.ker →+ OMA.S_mo_409690.QModZ,
      ∃ φ : H →+ OMA.S_mo_409690.QModZ, φ.comp f.ker.subtype = χ :=
    fun χ => ext_hom _ Subtype.val_injective χ
  have cl2 : ∀ φ : H →+ OMA.S_mo_409690.QModZ, φ.comp f.ker.subtype = 0 ↔
      ∃ ψ : OMA.S_mo_409690.ContChar P, ψ.toHom.comp f = φ := by
    intro φ
    constructor
    · intro hφ
      have : DiscreteTopology f.range := by
        have h1 : IsDiscrete (Set.range f) := isDiscrete_iff_discreteTopology.mpr hdisc
        rw [← AddMonoidHom.coe_range] at h1
        exact isDiscrete_iff_discreteTopology.mp h1
      obtain ⟨W, hWo, hW⟩ := exists_open_sep hP f.range
      let q : P →+ P ⧸ W := QuotientAddGroup.mk' W
      let j : H →+ P ⧸ W := q.comp f
      have hle : j.ker ≤ φ.ker := by
        intro x hx
        have hx' : f x ∈ W := by
          have : q (f x) = 0 := hx
          exact (QuotientAddGroup.eq_zero_iff _).mp this
        have hfx : f x = 0 := hW _ hx' ⟨x, rfl⟩
        have := DFunLike.congr_fun hφ ⟨x, hfx⟩
        exact this
      let φ' : H ⧸ j.ker →+ OMA.S_mo_409690.QModZ := QuotientAddGroup.lift j.ker φ hle
      obtain ⟨h, hh⟩ := ext_hom (QuotientAddGroup.kerLift j) (QuotientAddGroup.kerLift_injective j) φ'
      let ψ : P →+ OMA.S_mo_409690.QModZ := h.comp q
      have hWk : W ≤ ψ.ker := by
        intro w hw
        show h (q w) = 0
        have : q w = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hw
        rw [this, map_zero]
      refine ⟨⟨ψ, cont_of_open_ker ψ (AddSubgroup.isOpen_mono hWk hWo)⟩, ?_⟩
      ext x
      show h (q (f x)) = φ x
      have := DFunLike.congr_fun hh (QuotientAddGroup.mk x)
      simpa [φ', j] using this
    · rintro ⟨ψ, rfl⟩
      ext ⟨x, hx⟩
      simp [AddMonoidHom.mem_ker.mp hx]
  refine ⟨restr, cl2, ?_, ?_⟩
  · intro C _ g hg hker
    let r : (H →+ OMA.S_mo_409690.QModZ) →+ (f.ker →+ OMA.S_mo_409690.QModZ) :=
      { toFun := fun φ => φ.comp f.ker.subtype
        map_zero' := AddMonoidHom.zero_comp _
        map_add' := fun a b => AddMonoidHom.add_comp a b _ }
    have hr : Function.Surjective r := fun χ => restr χ
    have hk : g.ker = r.ker := by
      ext φ
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hker φ, ← cl2 φ]
      rfl
    let e1 := QuotientAddGroup.quotientKerEquivOfSurjective g hg
    let e2 := QuotientAddGroup.quotientAddEquivOfEq hk
    let e3 := QuotientAddGroup.quotientKerEquivOfSurjective r hr
    refine ⟨e1.symm.trans (e2.trans e3), fun φ => ?_⟩
    have : e1.symm (g φ) = (φ : (H →+ OMA.S_mo_409690.QModZ) ⧸ g.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    simp only [AddEquiv.trans_apply, this]
    rfl
  · intro n hn htor ψ
    constructor
    · intro h; exact continuous_le_rng bot_le h
    · intro h
      apply cont_of_open_ker
      have hnq : (0:ℚ) < n := by exact_mod_cast hn
      let N : Set OMA.S_mo_409690.QModZ :=
        (QuotientAddGroup.mk : ℚ → OMA.S_mo_409690.QModZ) '' Set.Ioo (-(1/(2*n:ℚ))) (1/(2*n))
      have hNo : IsOpen N := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
      have h0 : (0:OMA.S_mo_409690.QModZ) ∈ N := by
        refine ⟨0, ⟨?_, ?_⟩, rfl⟩
        · have : (0:ℚ) < 1/(2*n) := by positivity
          linarith
        · positivity
      have hsub : ψ ⁻¹' N ⊆ (ψ.ker : Set P) := by
        rintro p ⟨x, ⟨hx1, hx2⟩, hxp⟩
        have h1 : n • ψ p = 0 := by rw [← map_nsmul, htor, map_zero]
        rw [← hxp, ← QuotientAddGroup.mk_nsmul, AddCircle.coe_eq_zero_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hmx : (m:ℚ) = n * x := by simpa [nsmul_eq_mul] using hm
        have e : (n:ℚ) * (1/(2*n)) = 1/2 := by field_simp
        have a1 : (n:ℚ) * x < 1/2 := by rw [← e]; exact mul_lt_mul_of_pos_left hx2 hnq
        have a2 : -(1/2:ℚ) < n * x := by
          have := mul_lt_mul_of_pos_left hx1 hnq
          rw [mul_neg, e] at this; exact this
        have b1 : m < 1 := by
          have : (m:ℚ) < 1 := by linarith
          exact_mod_cast this
        have b2 : -1 < m := by
          have : (-1:ℚ) < m := by linarith
          exact_mod_cast this
        have hm0 : m = 0 := by omega
        have hx0 : x = 0 := by
          have : (n:ℚ) * x = 0 := by rw [← hmx, hm0]; simp
          exact (mul_eq_zero.mp this).resolve_left hnq.ne'
        show ψ p = 0
        rw [← hxp, hx0]; rfl
      exact AddSubgroup.isOpen_of_mem_nhds ψ.ker
        (Filter.mem_of_superset ((h.isOpen_preimage N hNo).mem_nhds (show (0:P) ∈ ψ ⁻¹' N by simpa using h0)) hsub)

import OMAStatements.S_mo_283741
import Mathlib.Algebra.Category.Grp.Injective
namespace OMA.P_mo_283741
open OMA.S_mo_283741

noncomputable instance divT : DivisibleBy T ℤ where
  div x n := ((Classical.choose (QuotientAddGroup.mk_surjective x) / (n : ℝ) : ℝ) : T)
  div_zero x := by simp
  div_cancel {n} x hn := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn']
    exact Classical.choose_spec (QuotientAddGroup.mk_surjective x)

noncomputable def π : ℝ →+ T := QuotientAddGroup.mk' _

lemma π_apply (x : ℝ) : π x = (x : T) := rfl

lemma coe_int (n : ℤ) : ((n : ℝ) : T) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

end OMA.P_mo_283741

open OMA.S_mo_283741 OMA.P_mo_283741 in
/-- Extend holonomy from b.range into the divisible group T (Baer), extend again to the free group,
lift basis values to ℝ, and take w = I - r∘b, which is integral. -/
theorem OMA.solution : type_of% @OMA.S_mo_283741.main := by
  intro ι C3 C4 _ _ Z b u I hbu hIu hper
  have hT : Module.Baer ℤ T := Module.Baer.of_divisible T
  -- holonomy on C3 / ker b
  let g : C3 ⧸ b.ker →+ T := QuotientAddGroup.lift b.ker (π.comp I) (by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    obtain ⟨n, hn⟩ := hper x hx
    simp only [AddMonoidHom.comp_apply, π_apply, ← hn, coe_int])
  obtain ⟨h, hh⟩ := hT.extension_property_addMonoidHom (QuotientAddGroup.kerLift b)
    (QuotientAddGroup.kerLift_injective b) g
  have hhb : ∀ x, h (b x) = (I x : T) := by
    intro x
    have := congrArg (fun φ : C3 ⧸ b.ker →+ T => φ (QuotientAddGroup.mk x)) hh
    simpa [g, QuotientAddGroup.kerLift_mk, π_apply] using this
  obtain ⟨H, hH⟩ := hT.extension_property_addMonoidHom Z.subtype Subtype.val_injective h
  have hc : ∀ i : ι, ∃ c : ℝ, (c : T) = H (Finsupp.single i 1) := fun i =>
    QuotientAddGroup.mk_surjective _
  choose c hc using hc
  let r : (ι →₀ ℤ) →+ ℝ := Finsupp.liftAddHom (fun i => zmultiplesHom ℝ (c i))
  have hr : π.comp r = H := by
    ext i
    simp [r, π_apply, hc]
  have hrz : ∀ z : Z, h z = (r z.val : T) := by
    intro z
    rw [← π_apply, ← AddMonoidHom.comp_apply, hr, ← hH]
    rfl
  have hw : ∀ x, ∃ n : ℤ, (n : ℝ) = I x - r (b x).val := by
    intro x
    have h0 : ((I x - r (b x).val : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, ← hrz, hhb, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, by simpa using hn⟩
  choose wf hwf using hw
  let w : C3 →+ ℤ := AddMonoidHom.mk' wf (by
    intro x y
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hwf, hwf, hwf, map_add, map_add, AddSubgroup.coe_add, map_add]
    ring)
  have hwx : ∀ x, (w x : ℝ) = I x - r (b x).val := hwf
  refine ⟨h, r, w, hhb, hrz, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hwx]; ring
  · intro y
    apply Int.cast_injective (α := ℝ)
    rw [hwx, hbu, hIu]; simp
  · intro x hx
    rw [hwx, hx]; simp
  · intro k
    constructor
    · intro hk
      let a : (Z ⧸ b.range) →+ T := QuotientAddGroup.lift b.range (k - h) (by
        rintro _ ⟨x, rfl⟩
        rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, hk, hhb, sub_self])
      refine ⟨a, ?_, ?_⟩
      · intro z
        simp [a]
      · intro a' ha'
        apply QuotientAddGroup.addMonoidHom_ext
        ext z
        have := ha' z
        simp [a]
        rw [this]; abel
    · rintro ⟨a, ha, -⟩ x
      rw [ha, hhb]
      have : (QuotientAddGroup.mk' b.range) (b x) = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact ⟨x, rfl⟩
      rw [this, map_zero, add_zero]

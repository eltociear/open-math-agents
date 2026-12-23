import OMAStatements.S_mo_414916
import Mathlib

namespace OMA.Pre414916
open OMA.S_mo_414916

theorem mem_lat (τ : ℂ) (n m : ℤ) : (n : ℂ) + m * τ ∈ lattice τ := by
  unfold lattice
  have h1 : (1 : ℂ) ∈ AddSubgroup.closure ({1, τ} : Set ℂ) := AddSubgroup.subset_closure (by simp)
  have h2 : τ ∈ AddSubgroup.closure ({1, τ} : Set ℂ) := AddSubgroup.subset_closure (by simp)
  have := AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h1 n) (AddSubgroup.zsmul_mem _ h2 m)
  simpa using this

theorem const (τ : ℂ) (hτ : 0 < τ.im) (f : Torus τ → ℂ) (hf : IsHol τ f) (z : ℂ) :
    f (QuotientAddGroup.mk z) = f 0 := by
  have hf' : Differentiable ℂ (fun z : ℂ => f (QuotientAddGroup.mk z)) := hf
  have hper : ∀ (z : ℂ) (n m : ℤ),
      f (QuotientAddGroup.mk (z + ((n : ℂ) + m * τ))) = f (QuotientAddGroup.mk z) := by
    intro z n m
    congr 1
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (mem_lat τ n m), add_zero]
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * τ) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hbK : Bornology.IsBounded ((fun z : ℂ => f (QuotientAddGroup.mk z)) '' K) :=
    (hK.image hf'.continuous).isBounded
  have hsub : Set.range (fun z : ℂ => f (QuotientAddGroup.mk z)) ⊆
      (fun z : ℂ => f (QuotientAddGroup.mk z)) '' K := by
    rintro _ ⟨z, rfl⟩
    have him : τ.im ≠ 0 := hτ.ne'
    have hz : z = ((z.re - z.im / τ.im * τ.re : ℝ) : ℂ) + ((z.im / τ.im : ℝ) : ℂ) * τ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]
        rw [zero_add, div_mul_cancel₀ _ him]
    set a : ℝ := z.re - z.im / τ.im * τ.re
    set b : ℝ := z.im / τ.im
    refine ⟨((Int.fract a : ℝ) : ℂ) + (Int.fract b : ℝ) * τ, ⟨(Int.fract a, Int.fract b),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
      rfl⟩, ?_⟩
    have h := hper (((Int.fract a : ℝ) : ℂ) + (Int.fract b : ℝ) * τ) ⌊a⌋ ⌊b⌋
    change f (QuotientAddGroup.mk (((Int.fract a : ℝ) : ℂ) + (Int.fract b : ℝ) * τ)) =
      f (QuotientAddGroup.mk z)
    rw [← h]
    congr 2
    have h1 : (a : ℂ) = ((Int.fract a : ℝ) : ℂ) + ((⌊a⌋ : ℤ) : ℂ) := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
    have h2 : (b : ℂ) = ((Int.fract b : ℝ) : ℂ) + ((⌊b⌋ : ℤ) : ℂ) := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
    rw [hz, h1, h2]
    ring
  have hb := hbK.subset hsub
  have h := hf'.apply_eq_apply_of_bounded hb z 0
  simpa using h

end OMA.Pre414916

open OMA.S_mo_414916 OMA.Pre414916 in
theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  constructor
  · refine ⟨fun _ => 0, (differentiable_const (0 : ℂ) : Differentiable ℂ fun _ : ℂ => (0 : ℂ)), ?_⟩
    intro g hg h0
    refine ⟨fun _ => 0, (differentiable_const (0 : ℂ) : Differentiable ℂ fun _ : ℂ => (0 : ℂ)), ?_⟩
    funext x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [const τ hτ g hg z, h0]
    simp
  · rintro ⟨F, hF, -, hd⟩
    apply hd
    have : (fun z : ℂ => F (QuotientAddGroup.mk z)) = fun _ => F 0 := funext (const τ hτ F hF)
    rw [this]
    simp

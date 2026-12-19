import OMAStatements.S_mo_263444
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
open Module

namespace OMA.P_mo_263444

/-- K with scalar action twisted by Frobenius. -/
def Tw (K : Type) (_p : ℕ) : Type := K

def ofK {K : Type} (p : ℕ) (x : K) : Tw K p := x

def toK {K : Type} {p : ℕ} (x : Tw K p) : K := x

instance (K : Type) [Field K] (p : ℕ) : AddCommGroup (Tw K p) := inferInstanceAs (AddCommGroup K)

noncomputable instance (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Module K (Tw K p) :=
  letI : Module K (Tw K p) := inferInstanceAs (Module K K)
  Module.compHom (Tw K p) (frobenius K p)

theorem smul_ofK (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (c x : K) :
    c • ofK p x = ofK p (c ^ p * x) := rfl

theorem toK_ofK {K : Type} {p : ℕ} (x : K) : toK (ofK p x) = x := rfl

theorem ofK_toK {K : Type} {p : ℕ} (x : Tw K p) : ofK p (toK x) = x := rfl

theorem ofK_add {K : Type} [Field K] {p : ℕ} (x y : K) : ofK p (x + y) = ofK p x + ofK p y := rfl

end OMA.P_mo_263444

open OMA.P_mo_263444 in
/-- A Frobenius-semilinear surjection K^(p-1) → K^(p-1) forces [K:K^p] ≤ 1, so K is perfect and q = 0, contradicting surjectivity of q. -/
theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q _ hker hsurj
  rintro ⟨f, hfs, hf⟩
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le K p (by omega)⟩
  have hp1 : 0 < p - 1 := by omega
  let f' : (Fin (p - 1) → K) →ₗ[K] (Fin (p - 1) → Tw K p) :=
    { toFun := fun v i => ofK p (f v i)
      map_add' := fun a b => by
        funext i
        rw [map_add]
        rfl
      map_smul' := fun a v => by
        funext i
        simp only [hf, Pi.smul_apply, RingHom.id_apply, smul_ofK]
        rfl }
  have hfs' : Function.Surjective f' := by
    intro w
    obtain ⟨v, hv⟩ := hfs (fun i => toK (w i))
    exact ⟨v, funext fun i => by
      show ofK p (f v i) = w i
      rw [hv]; rfl⟩
  have : Module.Finite K (Fin (p - 1) → Tw K p) := Module.Finite.of_surjective f' hfs'
  have : Module.Finite K (Tw K p) :=
    Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun _ : Fin (p - 1) => Tw K p)
      (⟨0, hp1⟩ : Fin (p - 1))) (fun t => ⟨fun _ => t, rfl⟩)
  have hrank : finrank K (Fin (p - 1) → Tw K p) ≤ p - 1 := by
    have := LinearMap.finrank_range_le f'
    rw [LinearMap.range_eq_top.mpr hfs', finrank_top, Module.finrank_pi, Fintype.card_fin] at this
    exact this
  rw [Module.finrank_pi_fintype] at hrank
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrank
  have h1 : finrank K (Tw K p) ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact hrank) hp1
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  have hpow : ∀ x : K, ∃ a : K, a ^ p = x := by
    intro x
    obtain ⟨c, hc⟩ := hv (ofK p 1)
    obtain ⟨d, hd⟩ := hv (ofK p x)
    rw [← ofK_toK v, smul_ofK] at hc hd
    have hc' : c ^ p * toK v = 1 := hc
    have hd' : d ^ p * toK v = x := hd
    have hc0 : c ^ p ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hc'; exact zero_ne_one hc'
    refine ⟨d * c⁻¹, ?_⟩
    rw [mul_pow, inv_pow, ← hd']
    have : toK v = (c ^ p)⁻¹ := by exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hc')
    rw [this]
  obtain ⟨x, hx⟩ := hsurj (fun _ => 1)
  have h0 := (hker x).mpr (hpow x)
  rw [h0] at hx
  have := congrFun hx ⟨0, hp1⟩
  exact zero_ne_one this

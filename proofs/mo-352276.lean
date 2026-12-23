import OMAStatements.S_mo_352276
import Mathlib

namespace OMA.P_mo_352276
open OMA.S_mo_352276

variable {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B] (ε : B →ₐ[R] R)

theorem gen_equiv {A : Type*} [CommRing A] [Algebra R A] (P : (B →ₐ[R] A) → Prop)
    (ha : ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
      P (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))))
    (hb : ∀ φ : B →ₐ[R] A, P φ →
      ∃ n : ℕ, ∀ a ∈ RingHom.ker ε.toRingHom ^ (n + 1), φ a = 0) :
    ∃ e : FormalCompPt R B ε A ≃ { φ : B →ₐ[R] A // P φ },
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  have hF : Function.Bijective
      (Quotient.lift (s := formalCompSetoid R B ε A)
        (fun x : InfinitesimalPt R B ε A =>
          (⟨x.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (x.1 + 1))),
            ha x.1 x.2⟩ : { φ : B →ₐ[R] A // P φ }))
        (fun x y h => Subtype.ext (show _ = _ from h))) := by
    constructor
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_)
      exact Quotient.sound (show formalCompRel R B ε A x y from congrArg Subtype.val h)
    · rintro ⟨φ, hφ⟩
      obtain ⟨n, hn⟩ := hb φ hφ
      refine ⟨Quotient.mk _ ⟨n, Ideal.Quotient.liftₐ _ φ hn⟩, Subtype.ext ?_⟩
      exact Ideal.Quotient.liftₐ_comp _ _ _
  exact ⟨Equiv.ofBijective _ hF, fun n ψ => rfl⟩

theorem nil_comp {A : Type*} [CommRing A] [Algebra R A] (n : ℕ)
    (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A) (b : B)
    (hb : b ∈ RingHom.ker ε.toRingHom) :
    (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) b) ^ (n + 1) = 0 := by
  rw [← map_pow]
  show ψ (Ideal.Quotient.mk (RingHom.ker ε.toRingHom ^ (n + 1)) (b ^ (n + 1))) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hb (n + 1)), map_zero]

theorem kill {A : Type*} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A)
    (h : IsNilpotent ((RingHom.ker ε.toRingHom).map φ.toRingHom)) :
    ∃ n : ℕ, ∀ a ∈ RingHom.ker ε.toRingHom ^ (n + 1), φ a = 0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun a ha => ?_⟩
  have h1 : φ.toRingHom a ∈ ((RingHom.ker ε.toRingHom).map φ.toRingHom) ^ (N + 1) := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  rw [pow_succ, hN, zero_mul, Ideal.zero_eq_bot, Ideal.mem_bot] at h1
  exact h1

theorem nil_of_le {A : Type*} [CommRing A] (K J : Ideal A) (hJ : IsNilpotent J) (h : K ≤ J) :
    IsNilpotent K := by
  obtain ⟨N, hN⟩ := hJ
  refine ⟨N, ?_⟩
  have h2 := Ideal.pow_right_mono h N
  rw [hN, Ideal.zero_eq_bot] at h2
  rw [Ideal.zero_eq_bot]
  exact le_bot_iff.mp h2

theorem p1 {A : Type*} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
      RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := by
  constructor
  · intro h b hb
    rw [Ideal.mem_comap, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    exact h p hp hb
  · intro h p hp b hb
    have := hp
    exact (nilradical_le_prime p) (h hb)

theorem p2 {A : Type*} [CommRing A] [Algebra R A]
    (h : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    ∃ e : FormalCompPt R B ε A ≃ SetTheoreticPt R B ε A,
      (∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) := by
  refine gen_equiv ε
    (fun φ : B →ₐ[R] A =>
      ∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ?_ ?_
  · intro n ψ p hp b hb
    exact hp.mem_of_pow_mem (n + 1)
      (show (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) b) ^ (n + 1) ∈ p by
        rw [nil_comp ε n ψ b hb]; exact p.zero_mem)
  · intro φ hφ
    have hle : (RingHom.ker ε.toRingHom).map φ.toRingHom ≤ nilradical A :=
      Ideal.map_le_iff_le_comap.mpr ((p1 ε φ).mp hφ)
    apply kill ε φ
    rcases h with hfg | hN
    · exact (Ideal.FG.isNilpotent_iff_le_nilradical (hfg.map _)).mpr hle
    · exact nil_of_le _ _ hN hle

theorem p4 {A : Type*} [CommRing A] [Algebra R A] (J : Ideal A) (φ : B →ₐ[R] A) :
    (Ideal.Quotient.mkₐ R J).comp φ =
      (Ideal.Quotient.mkₐ R J).comp ((Algebra.ofId R A).comp ε) ↔
      RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom := by
  constructor
  · intro h b hb
    have hb' : ε b = 0 := hb
    have h1 : Ideal.Quotient.mk J (φ b) = Ideal.Quotient.mk J ((Algebra.ofId R A) (ε b)) :=
      AlgHom.congr_fun h b
    rw [hb', map_zero, map_zero] at h1
    show φ b ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro h
    apply AlgHom.ext
    intro b
    show Ideal.Quotient.mk J (φ b) = Ideal.Quotient.mk J (algebraMap R A (ε b))
    apply Ideal.Quotient.eq.mpr
    have hk : b - algebraMap R B (ε b) ∈ RingHom.ker ε.toRingHom := by
      show ε (b - algebraMap R B (ε b)) = 0
      rw [map_sub, AlgHom.commutes]
      exact sub_self _
    have h2 : φ (b - algebraMap R B (ε b)) ∈ J := h hk
    rw [map_sub, AlgHom.commutes] at h2
    exact h2

theorem p5 {A : Type*} [CommRing A] [Algebra R A] (J : Ideal A) (hJ : IsNilpotent J)
    (hle : nilradical A ≤ J) :
    ∃ eJ : FormalCompPt R B ε A ≃
        { φ : B →ₐ[R] A // RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom },
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (eJ (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  refine gen_equiv ε
    (fun φ : B →ₐ[R] A => RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom) ?_ ?_
  · intro n ψ b hb
    exact hle (mem_nilradical.mpr ⟨n + 1, nil_comp ε n ψ b hb⟩)
  · intro φ hφ
    exact kill ε φ (nil_of_le _ _ hJ (Ideal.map_le_iff_le_comap.mpr hφ))

end OMA.P_mo_352276

open OMA.S_mo_352276 OMA.P_mo_352276 in
/-- A map lands in the section set-theoretically iff it sends the kernel into the nilradical; under either finiteness hypothesis the image of the kernel generates a nilpotent ideal, so the map factors through a finite infinitesimal neighbourhood, giving the bijection with the colimit. -/
theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨fun φ => p1 ε φ, fun h => p2 ε h, ?_, fun J φ => p4 ε J φ, fun J hJ hle => p5 ε J hJ hle⟩
  intro A A' _ _ _ _ f φ p hp b hb
  have := hp
  have h := φ.2 (p.comap f.toRingHom) inferInstance hb
  exact h

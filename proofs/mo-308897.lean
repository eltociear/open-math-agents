import OMAStatements.S_mo_308897
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_308897

open OMA.S_mo_308897

theorem perm2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

theorem swap_ne : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide

theorem mem_inv {P E : Type} [AddCommGroup P] [Ring E] [StarRing E] (x : P × P × E) :
    x ∈ s2Invariants P E ↔ x.2.1 = x.1 ∧ star x.2.2 = x.2.2 := by
  constructor
  · intro h
    have h1 := h (Equiv.swap 0 1)
    simp only [s2Act, swap_ne, if_false] at h1
    obtain ⟨a, b, c⟩ := x
    simp only [Prod.mk.injEq] at h1
    exact ⟨h1.1, h1.2.2⟩
  · rintro ⟨h1, h2⟩ σ
    rcases perm2_cases σ with rfl | rfl
    · simp [s2Act]
    · obtain ⟨a, b, c⟩ := x
      simp only at h1 h2
      simp only [s2Act, swap_ne, if_false, h1, h2]

theorem part1 (P E : Type) [AddCommGroup P] [Ring E] [StarRing E] :
      (∀ σ τ x, s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x)) ∧
      (∀ x, s2Act (P := P) (E := E) 1 x = x) ∧
      (∀ σ x y, s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y) ∧
      Nonempty (s2Invariants P E ≃+ P × selfAdjoint E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ τ x
    have hss : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    rcases perm2_cases σ with rfl | rfl <;> rcases perm2_cases τ with rfl | rfl
    · simp [s2Act]
    · simp [s2Act]
    · simp [s2Act]
    · obtain ⟨a, b, c⟩ := x
      simp only [hss, s2Act, swap_ne, if_false, Equiv.Perm.one_apply, if_true, star_star]
  · intro x; simp [s2Act]
  · intro σ x y
    rcases perm2_cases σ with rfl | rfl
    · simp [s2Act]
    · obtain ⟨a, b, c⟩ := x
      obtain ⟨a', b', c'⟩ := y
      simp only [s2Act, swap_ne, if_false, Prod.mk_add_mk, star_add]
  · refine ⟨
      { toFun := fun x => (x.1.1, ⟨x.1.2.2, ((mem_inv x.1).1 x.2).2⟩)
        invFun := fun y => ⟨(y.1, y.1, y.2.1), (mem_inv _).2 ⟨rfl, y.2.2⟩⟩
        left_inv := ?_
        right_inv := ?_
        map_add' := ?_ }⟩
    · rintro ⟨⟨a, b, c⟩, h⟩
      have := ((mem_inv _).1 h).1
      simp only at this
      subst this
      rfl
    · rintro ⟨a, b⟩
      rfl
    · rintro ⟨⟨a, b, c⟩, h⟩ ⟨⟨a', b', c'⟩, h'⟩
      rfl

theorem part2 (P E : Type) [AddCommGroup P] [Ring E] [StarRing E] :
      Function.Injective (picPullback P E) ∧
      Set.range (picPullback P E) = (s2Invariants P E : Set (P × P × E)) ∧
      (∀ y : P × selfAdjoint E, picNorm P E (picPullback P E y) = y + y) ∧
      (∀ x : P × P × E, picPullback P E (picNorm P E x) = x + s2Act (Equiv.swap 0 1) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [picPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, -, h3⟩ := h
    subst h1
    rw [Subtype.ext h3]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (mem_inv _).2 ⟨rfl, y.2.2⟩
    · intro hx
      have h := (mem_inv x).1 hx
      refine ⟨(x.1, ⟨x.2.2, h.2⟩), ?_⟩
      obtain ⟨a, b, c⟩ := x
      simp only at h
      simp only [picPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h.1]
  · rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      show b.1 + star b.1 = b.1 + b.1
      rw [b.2.star_eq]
  · rintro ⟨a, b, c⟩
    simp only [picPullback, picNorm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, s2Act, swap_ne,
      if_false, Prod.mk_add_mk]
    rw [add_comm b a]

theorem part3 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
      (∃ χ₁ χ₂ : Equiv.Perm (Fin 2) →* kˣ, χ₁ ≠ χ₂) ∧
      ∀ ε : kˣ, ε * ε = 1 →
        ∃! χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * ε = 1 := by
  let sg : Equiv.Perm (Fin 2) →* kˣ :=
    (Units.map (Int.castRingHom k).toMonoidHom).comp Equiv.Perm.sign
  have hsg : ((sg (Equiv.swap 0 1) : kˣ) : k) = -1 := by
    simp [sg]
  have hne : (-1 : k) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  have hext : ∀ χ χ' : Equiv.Perm (Fin 2) →* kˣ,
      χ (Equiv.swap 0 1) = χ' (Equiv.swap 0 1) → χ = χ' := by
    intro χ χ' h
    ext σ
    rcases perm2_cases σ with rfl | rfl
    · simp
    · rw [h]
  refine ⟨⟨1, sg, ?_⟩, ?_⟩
  · intro h
    have := congrArg (fun χ : Equiv.Perm (Fin 2) →* kˣ => ((χ (Equiv.swap 0 1) : kˣ) : k)) h
    simp only [MonoidHom.one_apply, Units.val_one] at this
    rw [hsg] at this
    exact hne this.symm
  · intro ε hε
    have hε' : (ε : k) * ε = 1 := by
      have := congrArg (fun u : kˣ => (u : k)) hε
      simp only [Units.val_mul, Units.val_one] at this
      exact this
    have hcases : (ε : k) = 1 ∨ (ε : k) = -1 := mul_self_eq_one_iff.mp hε'
    have key : ∃ χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * ε = 1 := by
      rcases hcases with h | h
      · refine ⟨1, ?_⟩
        ext; simp [h]
      · refine ⟨sg, ?_⟩
        ext
        simp only [Units.val_mul, hsg, h, Units.val_one]
        ring
    obtain ⟨χ, hχ⟩ := key
    refine ⟨χ, hχ, fun χ' hχ' => hext _ _ ?_⟩
    have : χ' (Equiv.swap 0 1) * ε = χ (Equiv.swap 0 1) * ε := by rw [hχ, hχ']
    exact mul_right_cancel this

theorem part4 (E : Type) [Ring E] [StarRing E] [Invertible (2 : E)] (φ : E) :
      ∃! p : selfAdjoint E × skewAdjoint E, (p.1 : E) + (p.2 : E) = φ := by
  have hstar2 : star (2 : E) = 2 := by
    rw [← one_add_one_eq_two, star_add, star_one]
  have hsi : star (⅟(2 : E)) = ⅟2 := by
    symm
    apply invOf_eq_left_inv
    calc star (⅟(2 : E)) * 2 = star (⅟(2 : E)) * star 2 := by rw [hstar2]
      _ = star (2 * ⅟(2 : E)) := by rw [star_mul]
      _ = 1 := by rw [mul_invOf_self, star_one]
  have hc : ∀ x : E, ⅟(2 : E) * x = x * ⅟2 := by
    intro x
    have h2c : Commute (2 : E) x := Commute.ofNat_left 2 x
    exact (h2c.invOf_left).eq
  have hhalf : ∀ x : E, ⅟(2 : E) * (x + x) = x := by
    intro x
    rw [← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  let s : E := ⅟2 * (φ + star φ)
  let a : E := ⅟2 * (φ - star φ)
  have hs : s ∈ selfAdjoint E := by
    rw [selfAdjoint.mem_iff]
    simp only [s, star_mul, star_add, star_star, hsi]
    rw [hc, add_comm]
  have ha : a ∈ skewAdjoint E := by
    rw [skewAdjoint.mem_iff]
    simp only [a, star_mul, star_sub, star_star, hsi]
    rw [hc, ← neg_mul, neg_sub]
  refine ⟨(⟨s, hs⟩, ⟨a, ha⟩), ?_, ?_⟩
  · show ⅟2 * (φ + star φ) + ⅟2 * (φ - star φ) = φ
    rw [← mul_add]
    have : φ + star φ + (φ - star φ) = φ + φ := by abel
    rw [this, hhalf]
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ h
    simp only at h
    rw [selfAdjoint.mem_iff] at hu
    rw [skewAdjoint.mem_iff] at hv
    have hst : star φ = u - v := by
      rw [← h, star_add, hu, hv, sub_eq_add_neg]
    have hu' : s = u := by
      show ⅟2 * (φ + star φ) = u
      rw [hst, ← h]
      have : u + v + (u - v) = u + u := by abel
      rw [this, hhalf]
    have hv' : a = v := by
      show ⅟2 * (φ - star φ) = v
      rw [hst, ← h]
      have : u + v - (u - v) = v + v := by abel
      rw [this, hhalf]
    ext
    · exact hu'.symm
    · exact hv'.symm

end OMA.P_mo_308897

/-- Every claim is elementary: case on the two elements of S₂, describe invariants as (L, L, ψ)
with ψ self-adjoint, use trivial/sign characters with ε = ±1, and split φ = ½(φ+φ†) + ½(φ-φ†). -/
theorem OMA.solution : type_of% @OMA.S_mo_308897.main := by
  refine ⟨fun P E _ _ _ => OMA.P_mo_308897.part1 P E,
    fun P E _ _ _ => OMA.P_mo_308897.part2 P E,
    fun k _ h2 => OMA.P_mo_308897.part3 k h2,
    fun E _ _ _ φ => OMA.P_mo_308897.part4 E φ⟩

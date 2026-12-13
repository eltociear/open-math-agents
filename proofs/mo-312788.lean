import OMAStatements.S_mo_312788
import Mathlib

namespace OMA.P_mo_312788

/-- The hyperbolic form `x₁y₂ + x₂y₁` on `ℤ²` as a biadditive map. -/
def B : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1)
      (fun a b => by simp only [Prod.snd_add, Prod.fst_add]; ring))
    (fun a b => AddMonoidHom.ext (fun y => by
      show (a + b).1 * y.2 + (a + b).2 * y.1 = (a.1 * y.2 + a.2 * y.1) + (b.1 * y.2 + b.2 * y.1)
      simp only [Prod.snd_add, Prod.fst_add]
      ring))

theorem B_apply (x y : ℤ × ℤ) : B x y = x.1 * y.2 + x.2 * y.1 := rfl

theorem two_zero : (2 : ZMod 2) = 0 := by decide

theorem four_zero : (4 : ZMod 4) = 0 := by decide

end OMA.P_mo_312788

open OMA.P_mo_312788

/-- The Pontryagin-square identities follow by expanding biadditivity and substituting the cochain
relations (closed by `abel`); the mod-4 statements reduce to parity of an integer; the witnesses are
the hyperbolic form on `ℤ²`, multiplication on `ℤ`, and `δ₂ = 2` with `∪₁ = ` multiplication. -/
theorem OMA.solution : type_of% @OMA.S_mo_312788.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C1 C2 C3 C4 C5 _ _ _ _ _ δ1 δ2 δ3 δ4 cup12 cup21 cup13 cup31 cup22 cup23 cup32
      cup1_22 cup1_13 cup1_23 cup1_32 cup1_33 h1 h2 h3 h4 h5 h6 h7 h8 P
    have hP : ∀ x, P x = cup22 x x + cup1_23 x (δ2 x) := fun x => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨b, hb, hb3⟩
      rw [two_nsmul] at hb
      refine ⟨cup23 x b + cup1_33 b b, ?_⟩
      simp only [hP, map_add, AddMonoidHom.add_apply, h5, hb, h8 x b hb3]
      abel
    · rintro x y ⟨b, hb, hb3⟩
      rw [two_nsmul] at hb
      refine ⟨-(cup1_22 x y + cup1_22 x y),
        cup22 y x + cup1_32 b y + cup22 y y + cup1_23 y b + cup1_23 y (δ2 y), ?_⟩
      simp only [hP, two_nsmul, map_add, map_neg, AddMonoidHom.add_apply, h6, hb]
      abel
    · rintro x z ⟨b, hb, hb3⟩
      rw [two_nsmul] at hb
      refine ⟨cup12 z x + cup21 x z + cup12 z (δ1 z) + (cup1_13 z b + cup1_13 z b),
        cup13 z b, ?_⟩
      simp only [hP, map_add, map_zero, AddMonoidHom.add_apply, h1, h3, h4, h7 z b hb3, hb]
      abel
    · rintro x ⟨b, hb, hb3⟩
      rw [two_nsmul] at hb
      refine ⟨cup1_23 x b, ?_⟩
      simp only [hP, hb, map_add]
      abel
    · intro x y hx hy
      simp only [hP, map_add, map_zero, AddMonoidHom.add_apply, AddMonoidHom.zero_apply, hx, hy, h6]
      abel
  · intro C2 C3 C4 _ _ _ δ2 δ3 cup22 cup1_23 ev ν2 hev hν hw x hx
    obtain ⟨u, hu⟩ := hν
    obtain ⟨b, hb⟩ := hx
    obtain ⟨c, d, hcd⟩ := hw x ⟨b, hb⟩
    have e1 : cup22 x x = cup22 x ν2 + (δ3 c + 2 • d) := by
      rw [← hcd]
      abel
    have key : ev (cup22 x x + cup1_23 x (δ2 x)) =
        2 * (ev (cup22 x u) + ev d + ev (cup1_23 x b)) := by
      rw [map_add, e1, hu, hb]
      simp only [map_add, map_nsmul, hev, nsmul_eq_mul]
      push_cast
      ring
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ev (cup22 x x + cup1_23 x (δ2 x)) = 2 * n := ⟨_, key⟩
    intro q
    have hq : q = ((2 * n : ℤ) : ZMod 4) := congrArg (fun t : ℤ => (t : ZMod 4)) hn
    rw [hq]
    refine ⟨?_, ?_⟩
    · rw [map_intCast, Int.cast_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    · obtain ⟨j, hj | hj⟩ : ∃ j : ℤ, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
      · refine ⟨0, ?_⟩
        have v0 : (((0 : ZMod 2).val : ℕ) : ZMod 4) = 0 := by decide
        rw [v0, hj, mul_zero]
        push_cast
        calc (2 : ZMod 4) * (2 * (j : ZMod 4)) = 4 * (j : ZMod 4) := by ring
          _ = 0 := by rw [four_zero, zero_mul]
      · refine ⟨1, ?_⟩
        have v1 : (((1 : ZMod 2).val : ℕ) : ZMod 4) = 1 := by decide
        rw [v1, hj, mul_one]
        push_cast
        calc (2 : ZMod 4) * (2 * (j : ZMod 4) + 1) = 4 * (j : ZMod 4) + 2 := by ring
          _ = 2 := by rw [four_zero, zero_mul, zero_add]
  · refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, 0, 0, 0, 0, 0, 0, 0, B, 0, 0, 0, 0, 0, 0, 0, AddMonoidHom.id ℤ, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp
    · intro x; simp
    · intro z x; simp
    · intro x z; simp
    · intro x y; simp
    · intro x y
      simp only [AddMonoidHom.zero_apply, map_zero, B_apply]
      ring
    · intro z b _; simp
    · intro x b _; simp
    · intro c; simp
    · intro x; simp
    · intro x
      simp only [AddMonoidHom.id_apply, B_apply]
      have e : x.1 * x.2 + x.2 * x.1 = 2 * (x.1 * x.2) := by ring
      rw [e]
      push_cast
      rw [two_zero, zero_mul]
    · refine ⟨(1, 0), (0, 1), ?_, ?_, ?_, ?_⟩
      · simp [B_apply]
      · simp [B_apply]
      · simp [B_apply]
      · simp [B_apply]
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, AddMonoidHom.mul, AddMonoidHom.id ℤ, 1, 1, ?_, ?_, ?_⟩
    · intro x
      simp only [AddMonoidHom.mul_apply, AddMonoidHom.id_apply, mul_one]
      push_cast
      generalize (x : ZMod 2) = t
      revert t
      decide
    · simp
    · intro k
      simp only [AddMonoidHom.mul_apply, AddMonoidHom.id_apply, mul_one, Int.cast_one]
      revert k
      decide
  · refine ⟨ℤ, ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, AddMonoidHom.mul (2 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      AddMonoidHom.mul, AddMonoidHom.mul, 0, AddMonoidHom.id ℤ, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp
    · intro x; simp
    · intro z x; simp
    · intro x z; simp
    · intro x y; simp
    · intro x y
      simp only [AddMonoidHom.zero_apply, AddMonoidHom.mul_apply, map_zero]
      ring
    · intro z b _; simp
    · intro x b _; simp
    · intro c; simp
    · intro x y; simp
    · refine ⟨1, ⟨1, ?_, ?_⟩, ?_⟩
      · simp
      · simp
      · simp

import OMAStatements.S_mo_320325
import Mathlib

namespace OMA.P_mo_320325
open OMA.S_mo_320325

theorem evalMono (r a b : D6Weight) (h : D6WeightLE a b) :
    evalD6Root r a ≤ evalD6Root r b := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := b
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := r
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only [evalD6Root] at *
  gcongr

theorem prodMono (rs : List D6Weight) (a b : D6Weight) (h : D6WeightLE a b) :
    prodD6Roots rs a ≤ prodD6Roots rs b := by
  induction rs with
  | nil => simp [prodD6Roots]
  | cons r rest ih =>
    simp only [prodD6Roots]
    exact Nat.mul_le_mul (evalMono r a b h) ih

theorem dimMono (a b : D6Weight) (h : D6WeightLE a b) : d6WeylDim a ≤ d6WeylDim b :=
  Nat.div_le_div_right (prodMono _ _ _ h)

def L : List Nat := [1, 12, 32, 66, 77, 220, 352, 462, 495, 560, 792, 1287, 1638, 1728, 2079,
  2112, 2860, 4004, 4224, 4752, 4928, 8008, 8085, 8800, 9152, 9504, 11011, 11088, 11232, 13728,
  14014, 21021, 21450, 23100, 27027, 27456, 28314, 32032, 35750, 36036, 36960, 41184, 43680,
  45045, 45760, 48048, 48114, 54912, 55055, 57344, 63206, 66528, 75504, 82368, 84942, 90090,
  91520, 96096, 99099, 100672, 112112, 112320, 132132, 133056]

theorem boxF : ∀ a0 : Fin 9, ∀ a1 : Fin 4, ∀ a2 : Fin 3, ∀ a3 : Fin 3, ∀ a4 : Fin 5,
    ∀ a5 : Fin 5,
    d6WeylDim (a0.1, a1.1, a2.1, a3.1, a4.1, a5.1) ≤ 134805 →
      d6WeylDim (a0.1, a1.1, a2.1, a3.1, a4.1, a5.1) ∈ L := by
  decide +kernel

theorem box (a0 : Nat) (h0 : a0 < 9) (a1 : Nat) (h1 : a1 < 4) (a2 : Nat) (h2 : a2 < 3)
    (a3 : Nat) (h3 : a3 < 3) (a4 : Nat) (h4 : a4 < 5) (a5 : Nat) (h5 : a5 < 5) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805 → d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ L :=
  boxF ⟨a0, h0⟩ ⟨a1, h1⟩ ⟨a2, h2⟩ ⟨a3, h3⟩ ⟨a4, h4⟩ ⟨a5, h5⟩

theorem inL (a : D6Weight) (ha : d6WeylDim a ≤ 134805) : d6WeylDim a ∈ L := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := a
  have k0 : d6WeylDim (9, 0, 0, 0, 0, 0) = 136136 := by decide +kernel
  have k1 : d6WeylDim (0, 4, 0, 0, 0, 0) = 222156 := by decide +kernel
  have k2 : d6WeylDim (0, 0, 3, 0, 0, 0) = 428064 := by decide +kernel
  have k3 : d6WeylDim (0, 0, 0, 3, 0, 0) = 2550548 := by decide +kernel
  have k4 : d6WeylDim (0, 0, 0, 0, 5, 0) = 151008 := by decide +kernel
  have k5 : d6WeylDim (0, 0, 0, 0, 0, 5) = 151008 := by decide +kernel
  by_cases h0 : a0 < 9
  · by_cases h1 : a1 < 4
    · by_cases h2 : a2 < 3
      · by_cases h3 : a3 < 3
        · by_cases h4 : a4 < 5
          · by_cases h5 : a5 < 5
            · exact box a0 h0 a1 h1 a2 h2 a3 h3 a4 h4 a5 h5 ha
            · have := dimMono (0, 0, 0, 0, 0, 5) (a0, a1, a2, a3, a4, a5)
                (by simp only [D6WeightLE]; omega)
              omega
          · have := dimMono (0, 0, 0, 0, 5, 0) (a0, a1, a2, a3, a4, a5)
              (by simp only [D6WeightLE]; omega)
            omega
        · have := dimMono (0, 0, 0, 3, 0, 0) (a0, a1, a2, a3, a4, a5)
            (by simp only [D6WeightLE]; omega)
          omega
      · have := dimMono (0, 0, 3, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
          (by simp only [D6WeightLE]; omega)
        omega
    · have := dimMono (0, 4, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
        (by simp only [D6WeightLE]; omega)
      omega
  · have := dimMono (9, 0, 0, 0, 0, 0) (a0, a1, a2, a3, a4, a5)
      (by simp only [D6WeightLE]; omega)
    omega

theorem vneg_zero {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) : M.vneg M.vzero = M.vzero := by
  have h := M.vadd_neg M.vzero
  rw [M.vadd_comm, M.vadd_zero] at h
  exact h

theorem eq_of_vneg {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) (w : M.V)
    (h : M.vneg w = M.vzero) : w = M.vzero := by
  have h2 := M.vadd_neg w
  rw [h, M.vadd_zero] at h2
  exact h2

def invSub {g : ConcreteLieAlgebra} (I : ConcreteLieIdeal g) (M : ConcreteLieModule g) :
    ConcreteLieSubmodule M where
  mem := IsIdealInvariant I M
  zero_mem := fun x _ => M.act_zero_right x
  add_mem := fun hu hv x hx => by rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
  neg_mem := fun hv x hx => by rw [M.act_neg_right, hv x hx, vneg_zero]
  act_mem := fun y v hv x hx => by
    have hb := M.act_bracket y x v
    rw [hv _ (I.bracket_mem y hx), hv x hx, M.act_zero_right, M.vadd_comm, M.vadd_zero] at hb
    exact eq_of_vneg M _ hb.symm

end OMA.P_mo_320325

open OMA.P_mo_320325 OMA.S_mo_320325 in
/-- Invariants form a submodule; Weyl dimension is monotone, so a finite box check decides the
dimension claims; the E7-series identities are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_320325.main := by
  refine ⟨?_, dimMono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g I M
    refine ⟨⟨invSub I M, fun v => Iff.rfl⟩, ?_⟩
    intro hirr ⟨v, hv0, hv⟩ x hx w
    rcases hirr (invSub I M) with h | h
    · exact absurd (h v hv) hv0
    · exact h w x hx
  · intro a h
    have := inL a (by omega)
    rw [h] at this
    revert this; decide +kernel
  · intro a b h
    have ha := inL a (by omega)
    have hb := inL b (by omega)
    have key : ∀ x ∈ L, ∀ y ∈ L, x + y ≠ 134805 := by decide +kernel
    exact key _ ha _ hb h
  · intro a
    have key : ∀ x ∈ L, x ≠ 44 ∧ x ≠ 99 ∧ x ≠ 891 ∧ x ≠ 945 := by decide +kernel
    by_cases ha : d6WeylDim a ≤ 134805
    · exact key _ (inL a ha)
    · omega
  · decide +kernel
  · decide +kernel
  · decide +kernel

import OMAStatements.S_mo_445087
import Mathlib

namespace OMA.P_mo_445087

open OMA.S_mo_445087

def nsm' {H : Type} (addH : H → H → H) (zeroH : H) : ℕ → H → H
  | 0, _ => zeroH
  | n + 1, x => addH (nsm' addH zeroH n x) x

def zsm' {H : Type} (addH : H → H → H) (zeroH : H) : ℤ → H → H
  | Int.ofNat n, x => nsm' addH zeroH n x
  | Int.negSucc n, x => nsm' addH zeroH (n + 1) x

def acg {H : Type} (addH : H → H → H) (zeroH : H)
    (A : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (C : ∀ x y, addH x y = addH y x) (Z : ∀ x, addH x zeroH = x)
    (N : ∀ x, addH x x = zeroH) : AddCommGroup H where
  add := addH
  zero := zeroH
  neg := id
  sub := addH
  add_assoc := A
  zero_add x := by show addH zeroH x = x; rw [C]; exact Z x
  add_zero := Z
  add_comm := C
  neg_add_cancel := N
  sub_eq_add_neg _ _ := rfl
  nsmul := nsm' addH zeroH
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsm' addH zeroH
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem fold_eq {H : Type} [AddCommMonoid H] :
    ∀ (L : List H) (a : H), L.foldl (· + ·) a = a + L.foldl (· + ·) 0
  | [], a => by simp
  | x :: L, a => by
    simp only [List.foldl_cons]
    rw [fold_eq L (a + x), fold_eq L (0 + x)]
    abel

theorem parity_add (a b : ℕ) : parityBool (a + b) = xor (parityBool a) (parityBool b) := by
  unfold parityBool
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem part1 {H : Type} [AddCommGroup H] (NN : ∀ x : H, x + x = 0) (z : H) :
      (∀ u v t : H, t = (fun a b : H => a + b) ((fun a b : H => a + b) u v) z →
        johnsonLift (fun a b : H => a + b) (0 : H) z [u, v] = johnsonLift (fun a b : H => a + b) (0 : H) z [t]) ∧
      (∀ L₁ L₂ : List H, johnsonMove (fun a b : H => a + b) (0 : H) z L₁ L₂ →
        johnsonLift (fun a b : H => a + b) (0 : H) z L₁ = johnsonLift (fun a b : H => a + b) (0 : H) z L₂) ∧
      (∀ (chain : List (List H)) (L₁ L₂ : List H),
        chain.head? = some L₁ → chain.getLast? = some L₂ →
        isMoveChain (fun a b : H => a + b) (0 : H) z chain →
        johnsonLift (fun a b : H => a + b) (0 : H) z L₁ = johnsonLift (fun a b : H => a + b) (0 : H) z L₂) ∧
      (∀ L₁ L₂ : List H,
        johnsonLift (fun a b : H => a + b) (0 : H) z (L₁ ++ L₂) =
          (fun a b : H => a + b) (johnsonLift (fun a b : H => a + b) (0 : H) z L₁) (johnsonLift (fun a b : H => a + b) (0 : H) z L₂)) ∧
      (∀ ξ : H → Bool,
        (∀ x y, ξ ((fun a b : H => a + b) x y) = addMod2 (ξ x) (ξ y)) →
        ξ (0 : H) = false → ξ z = true →
        (∀ L₁ L₂ : List H,
          spinQuad (fun a b : H => a + b) (0 : H) z ξ (L₁ ++ L₂) =
            addMod2 (spinQuad (fun a b : H => a + b) (0 : H) z ξ L₁) (spinQuad (fun a b : H => a + b) (0 : H) z ξ L₂)) ∧
        (∀ (L₁ L₂ L₃ : List H) (k : Nat),
          johnsonLift (fun a b : H => a + b) (0 : H) z L₃ =
            (fun a b : H => a + b) ((fun a b : H => a + b) (johnsonLift (fun a b : H => a + b) (0 : H) z L₁) (johnsonLift (fun a b : H => a + b) (0 : H) z L₂))
              (if parityBool k then z else (0 : H)) →
          spinQuad (fun a b : H => a + b) (0 : H) z ξ L₃ =
            addMod2 (addMod2 (spinQuad (fun a b : H => a + b) (0 : H) z ξ L₁) (spinQuad (fun a b : H => a + b) (0 : H) z ξ L₂))
              (parityBool k))) ∧
      (∀ ξ₁ ξ₂ : H → Bool,
        (∀ x y, ξ₁ ((fun a b : H => a + b) x y) = addMod2 (ξ₁ x) (ξ₁ y)) →
        (∀ x y, ξ₂ ((fun a b : H => a + b) x y) = addMod2 (ξ₂ x) (ξ₂ y)) →
        ξ₁ z = true → ξ₂ z = true →
        addMod2 (ξ₁ z) (ξ₂ z) = false ∧
        (∀ L : List H,
          addMod2 (spinQuad (fun a b : H => a + b) (0 : H) z ξ₁ L) (spinQuad (fun a b : H => a + b) (0 : H) z ξ₂ L) =
            addMod2 (ξ₁ (johnsonLift (fun a b : H => a + b) (0 : H) z L)) (ξ₂ (johnsonLift (fun a b : H => a + b) (0 : H) z L)))) := by
  have n2 : ∀ x : H, (2 : ℤ) • x = 0 := fun x => by rw [two_zsmul, NN]
  have n2' : ∀ x : H, (2 : ℕ) • x = 0 := fun x => by rw [two_nsmul, NN]
  have lift_app : ∀ L₁ L₂ : List H,
      johnsonLift (fun a b : H => a + b) 0 z (L₁ ++ L₂) =
        johnsonLift (fun a b : H => a + b) 0 z L₁ + johnsonLift (fun a b : H => a + b) 0 z L₂ := by
    intro L₁ L₂
    unfold johnsonLift
    rw [List.foldl_append, fold_eq L₂, List.length_append, parity_add]
    cases parityBool L₁.length <;> cases parityBool L₂.length <;> simp <;> abel_nf <;> simp [n2]
  have p1 : ∀ u v t : H, t = u + v + z →
      johnsonLift (fun a b : H => a + b) 0 z [u, v] = johnsonLift (fun a b : H => a + b) 0 z [t] := by
    intro u v t ht
    subst ht
    unfold johnsonLift
    simp [parityBool]
    abel_nf
    simp [n2]
  have move : ∀ L₁ L₂ : List H, johnsonMove (fun a b : H => a + b) 0 z L₁ L₂ →
      johnsonLift (fun a b : H => a + b) 0 z L₁ = johnsonLift (fun a b : H => a + b) 0 z L₂ := by
    have lz : johnsonLift (fun a b : H => a + b) 0 z [z] = 0 := by
      unfold johnsonLift; simp [parityBool, NN]
    intro L₁ L₂ h
    rcases h with ⟨hl, hs⟩ | ⟨rest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨u, v, t, rest, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · unfold johnsonLift; rw [hl, hs]
    · show _ = johnsonLift (fun a b : H => a + b) 0 z ([z] ++ _)
      rw [lift_app, lz, zero_add]
    · show johnsonLift (fun a b : H => a + b) 0 z ([z] ++ _) = _
      rw [lift_app, lz, zero_add]
    · have ht' : t = u + v + z := by
        rw [← ht]
        beta_reduce
        rw [show u + v + (t + (u + v)) = t + ((u + v) + (u + v)) by abel, NN, add_zero]
      show johnsonLift (fun a b : H => a + b) 0 z ([u, v] ++ rest) =
        johnsonLift (fun a b : H => a + b) 0 z ([t] ++ rest)
      rw [lift_app, lift_app, p1 u v t ht']
    · have ht' : t = u + v + z := by
        rw [← ht]
        beta_reduce
        rw [show u + v + (t + (u + v)) = t + ((u + v) + (u + v)) by abel, NN, add_zero]
      show johnsonLift (fun a b : H => a + b) 0 z ([t] ++ rest) =
        johnsonLift (fun a b : H => a + b) 0 z ([u, v] ++ rest)
      rw [lift_app, lift_app, p1 u v t ht']
  refine ⟨fun u v t ht => p1 u v t ht, move, ?_, lift_app, ?_, ?_⟩
  · intro chain
    induction chain with
    | nil => intro L₁ L₂ h; simp at h
    | cons L rest ih =>
      intro L₁ L₂ h1 h2 hc
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      cases rest with
      | nil => simp at h2; rw [h2]
      | cons L' rest' =>
        obtain ⟨hm, hc'⟩ := hc
        rw [move _ _ hm]
        exact ih L' L₂ rfl (by simpa using h2) hc'
  · intro ξ hξ h0 hz
    have ξw : ∀ b : Bool, ξ (if b then z else 0) = b := by
      intro b; cases b <;> simp [hz, h0]
    refine ⟨?_, ?_⟩
    · intro L₁ L₂
      unfold spinQuad
      rw [lift_app, hξ]
    · intro L₁ L₂ L₃ k h
      unfold spinQuad
      rw [h, hξ, hξ, ξw]
  · intro ξ₁ ξ₂ _ _ h1 h2
    refine ⟨by rw [h1, h2]; rfl, fun L => rfl⟩

end OMA.P_mo_445087

open OMA.P_mo_445087 in
/-- After viewing `(H, addH)` as an abelian group of exponent two, every identity is a
regrouping of finite sums together with the parity of the component count. -/
theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  open OMA.S_mo_445087 in
  refine ⟨?_, by decide⟩
  intro H addH zeroH z A C Z N
  letI := acg addH zeroH A C Z N
  exact part1 N z

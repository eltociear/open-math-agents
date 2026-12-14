import OMAStatements.S_mo_303125
import Mathlib

namespace OMA.P_mo_303125

open OMA.S_mo_303125

def e0 : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0

theorem lin2 {n m : Nat} {T₁ : RealTorus n} {T₂ : RealTorus m} (f : RealTorusHom T₁ T₂)
    (a b : Int) (u v : Fin n → Int) (i : Fin m) :
    f.map (fun j => a * u j + b * v j) i = a * f.map u i + b * f.map v i :=
  (f.map_add (fun j => a * u j) (fun j => b * v j) i).trans
    (congrArg₂ (· + ·) (f.map_smul a u i) (f.map_smul b v i))

theorem slin2 {n : Nat} (T : RealTorus n)
    (a b : Int) (u v : Fin n → Int) (i : Fin n) :
    T.sigma (fun j => a * u j + b * v j) i = a * T.sigma u i + b * T.sigma v i :=
  (T.sigma_add (fun j => a * u j) (fun j => b * v j) i).trans
    (congrArg₂ (· + ·) (T.sigma_smul a u i) (T.sigma_smul b v i))

theorem decomp {n : Nat} {T : RealTorus n} (h : DeligneHom T) (x : Fin 2 → Int) (i : Fin n) :
    h.map x i = x 0 * hodgeCochar h i + x 1 * T.sigma (hodgeCochar h) i := by
  have hx : x = fun j => x 0 * e0 j + x 1 * deligneTorus.sigma e0 j := by
    funext j
    fin_cases j <;> simp [e0, deligneTorus]
  have h1 := lin2 h (x 0) (x 1) e0 (deligneTorus.sigma e0) i
  rw [← hx] at h1
  rw [h1, h.map_sigma]
  rfl

theorem aniso_map {m : Nat} (h : DeligneHom (anisotropicTorus m)) (x : Fin 2 → Int)
    (i : Fin m) : h.map x i = (x 0 - x 1) * hodgeCochar h i := by
  rw [decomp]
  show x 0 * _ + x 1 * -(_) = _
  ring

def mkHom {n : Nat} (T : RealTorus n) (μ : Fin n → Int) : DeligneHom T where
  map x i := x 0 * μ i + x 1 * T.sigma μ i
  map_add x y i := by ring
  map_smul c x i := by ring
  map_sigma x i := by
    have hs : T.sigma (T.sigma μ) = μ := funext (T.sigma_invol μ)
    rw [slin2, hs]
    simp [deligneTorus]
    ring

theorem mkHom_map {n : Nat} (T : RealTorus n) (μ : Fin n → Int) (x : Fin 2 → Int) :
    (mkHom T μ).map x = fun i => x 0 * μ i + x 1 * T.sigma μ i := rfl

theorem part1 : ∀ (n m : Nat) (T : RealTorus n) (pi : RealTorusHom T (anisotropicTorus m))
      (hAd : DeligneHom (anisotropicTorus m)) (roots : List ((Fin m → Int) → Int)),
      ((∃ h : DeligneHom T, LiftsHom pi hAd h) ↔
        (∃ μ : Fin n → Int, ∀ i : Fin m, pi.map μ i = hodgeCochar hAd i)) ∧
      (∀ h : DeligneHom T, LiftsHom pi hAd h →
        (∀ i : Fin m, pi.map (weightCochar h) i = 0) ∧
        (∀ α ∈ roots, α (pi.map (hodgeCochar h)) = α (hodgeCochar hAd))) := by
  intro n m T pi hAd roots
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h, hl⟩
    exact ⟨hodgeCochar h, fun i => hl _ i⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨mkHom T μ, ?_⟩
    intro x i
    rw [mkHom_map, lin2, pi.map_sigma, aniso_map, hμ]
    show x 0 * _ + x 1 * -(pi.map μ i) = _
    rw [hμ]
    ring
  · intro h hl
    refine ⟨fun i => ?_, fun α _ => ?_⟩
    · have := hl (fun _ => 1) i
      rw [aniso_map] at this
      rw [show weightCochar h = h.map (fun _ => 1) from rfl, this]
      ring
    · have : pi.map (hodgeCochar h) = hodgeCochar hAd := funext (fun i => hl _ i)
      rw [this]

theorem kill_sl2 (X Y : Fin 3 → Int) :
    OMA.S_mo_303125.killingForm sl2Bracket X Y = 8 * X 0 * Y 0 + 4 * (X 1 * Y 2 + X 2 * Y 1) := by
  simp [OMA.S_mo_303125.killingForm, sl2Bracket, basis3]
  ring

theorem kill_so3 (X Y : Fin 3 → Int) :
    OMA.S_mo_303125.killingForm so3Bracket X Y = -2 * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) := by
  simp [OMA.S_mo_303125.killingForm, so3Bracket, basis3]
  ring

theorem nz3 (X : Fin 3 → Int) (h : ∃ i : Fin 3, X i ≠ 0) :
    0 < X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
  obtain ⟨i, hi⟩ := h
  have h0 := sq_nonneg (X 0)
  have h1 := sq_nonneg (X 1)
  have h2 := sq_nonneg (X 2)
  fin_cases i
  · have : 0 < X 0 ^ 2 := by positivity
    linarith
  · have : 0 < X 1 ^ 2 := by positivity
    linarith
  · have : 0 < X 2 ^ 2 := by positivity
    linarith

theorem part2 : DeligneWeightAxiom a1Roots pgl2ShimuraHom ∧
      IsCartanInvolution3 sl2Bracket sl2CartanInv ∧
      ¬ IsCompactLieAlg3 sl2Bracket ∧
      IsCompactLieAlg3 so3Bracket := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α hα
    simp only [a1Roots, List.mem_cons, List.mem_nil_iff, or_false] at hα
    rcases hα with rfl | rfl
    · right; right
      simp [hodgeCochar, pgl2ShimuraHom]
    · left
      simp [hodgeCochar, pgl2ShimuraHom]
  · intro X Y i
    fin_cases i
    · simp [sl2CartanInv]; ring
    · simp [sl2CartanInv]; ring
    · simp [sl2CartanInv]; ring
  · intro X Y i
    fin_cases i
    · simp [sl2CartanInv, sl2Bracket]
    · simp [sl2CartanInv, sl2Bracket]; ring
    · simp [sl2CartanInv, sl2Bracket]; ring
  · intro X i
    fin_cases i <;> simp [sl2CartanInv]
  · intro X hX
    have := nz3 X hX
    rw [kill_sl2]
    simp [sl2CartanInv]
    nlinarith
  · intro h
    have := h (fun i => if i.val = 0 then 1 else 0) ⟨0, by simp⟩
    rw [kill_sl2] at this
    simp at this
  · intro X hX
    have := nz3 X hX
    rw [kill_so3]
    nlinarith

theorem part3 : (¬ ∃ h : DeligneHom sl2Torus, LiftsHom sl2AdjointProj pgl2ShimuraHom h) ∧
      (∀ h : DeligneHom sl2Torus,
        DeligneWeightAxiom a1Roots (compHom sl2AdjointProj h) →
        ∀ (x : Fin 2 → Int) (i : Fin 1), h.map x i = 0) := by
  constructor
  · rintro ⟨h, hl⟩
    have := hl e0 0
    simp [sl2AdjointProj, pgl2ShimuraHom, e0] at this
    omega
  · intro h hw x i
    have h1 := hw (fun x => x ⟨0, by omega⟩) (by simp [a1Roots])
    have h2 : 2 * hodgeCochar h ⟨0, by omega⟩ = -1 ∨ 2 * hodgeCochar h ⟨0, by omega⟩ = 0 ∨
        2 * hodgeCochar h ⟨0, by omega⟩ = 1 := h1
    have h3 : hodgeCochar h ⟨0, by omega⟩ = 0 := by omega
    have h4 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
    have h5 := aniso_map (m := 1) h x i
    subst h4
    exact h5.trans (mul_eq_zero_of_right _ h3)

def liftW (m : Nat) (hAd : DeligneHom (anisotropicTorus m)) : DeligneHom (resWeilTorus m) where
  map x i :=
    if h : i.val < m then x 0 * hodgeCochar hAd ⟨i.val, h⟩
    else x 1 * hodgeCochar hAd ⟨i.val - m, by omega⟩
  map_add x y i := by
    by_cases h : i.val < m <;> simp [h] <;> ring
  map_smul c x i := by
    by_cases h : i.val < m <;> simp [h] <;> ring
  map_sigma x i := by
    by_cases h : i.val < m
    · have h2 : ¬ (i.val + m < m) := by omega
      simp [resWeilTorus, deligneTorus, h, h2]
    · have h2 : i.val - m < m := by omega
      simp [resWeilTorus, deligneTorus, h, h2]

theorem liftW_lifts (m : Nat) (hAd : DeligneHom (anisotropicTorus m)) :
    LiftsHom (resWeilProj m) hAd (liftW m hAd) := by
  intro x i
  have h1 : i.val < m := i.isLt
  have h2 : ¬ (i.val + m < m) := by omega
  rw [aniso_map]
  simp [resWeilProj, liftW, h1, h2]
  ring

theorem part4 : ∃ h : DeligneHom gl2Torus,
      LiftsHom gl2AdjointProj pgl2ShimuraHom h ∧
      (∀ i : Fin 1, gl2AdjointProj.map (weightCochar h) i = 0) ∧
      (∃ j : Fin 2, weightCochar h j ≠ 0) := by
  refine ⟨liftW 1 pgl2ShimuraHom, liftW_lifts 1 pgl2ShimuraHom, ?_, ⟨0, ?_⟩⟩
  · intro i
    have t := liftW_lifts 1 pgl2ShimuraHom (fun _ => 1) i
    have e := aniso_map (m := 1) pgl2ShimuraHom (fun _ => 1) i
    exact t.trans (e.trans (by simp))
  · simp [weightCochar, liftW, hodgeCochar, pgl2ShimuraHom]

end OMA.P_mo_303125

open OMA.S_mo_303125 OMA.P_mo_303125 in
theorem OMA.solution : type_of% @OMA.S_mo_303125.main :=
  ⟨part1, part2, part3, part4, fun m hAd => ⟨liftW m hAd, liftW_lifts m hAd⟩⟩

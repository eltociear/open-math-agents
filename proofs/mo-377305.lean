import OMAStatements.S_mo_377305
import Mathlib.Tactic

namespace OMA.P_mo_377305
open OMA.S_mo_377305

theorem sumFinM_eq {M : Type} [AddCommGroup M] (r : Nat) (f : Fin r → M) :
    sumFinM r f = ∑ i, f i := by
  induction r with
  | zero => rfl
  | succ k ih => rw [sumFinM, ih, Fin.sum_univ_castSucc]; rfl

theorem sumFinR_eq {R : Type} [CommRing R] (g : Nat) (f : Fin g → R) :
    sumFinR g f = ∑ i, f i := by
  induction g with
  | zero => rfl
  | succ k ih => rw [sumFinR, ih, Fin.sum_univ_castSucc]; rfl

section act
variable {R M : Type} [CommRing R] [AddCommGroup M] (act : RModAction R M)

def smulHom (a : R) : M →+ M := AddMonoidHom.mk' (act.smul a) (act.smul_add a)

theorem smul_zero' (a : R) : act.smul a 0 = 0 := (smulHom act a).map_zero

theorem smul_sub' (a : R) (x y : M) : act.smul a (x - y) = act.smul a x - act.smul a y :=
  (smulHom act a).map_sub x y

theorem smul_sum' {r : Nat} (a : R) (f : Fin r → M) :
    act.smul a (∑ i, f i) = ∑ i, act.smul a (f i) := map_sum (smulHom act a) f _

theorem zero_smul' (x : M) : act.smul 0 x = 0 := by
  have h := act.add_smul 0 0 x
  rw [add_zero] at h
  have : act.smul 0 x + act.smul 0 x - act.smul 0 x = act.smul 0 x - act.smul 0 x := by rw [← h]
  simpa using this

theorem sub_smul' (a b : R) (x : M) : act.smul (a - b) x = act.smul a x - act.smul b x := by
  have h := act.add_smul (a - b) b x
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem ext_eq {r : Nat} (ψ : (Fin r → Int) → M) (c : Fin r → R) :
    tateExtension r act ψ c = ∑ i, act.smul (c i) (ψ (stdBasis r i)) := by
  unfold tateExtension; rw [sumFinM_eq]

theorem ext_sub {r : Nat} (ψ : (Fin r → Int) → M) (c d : Fin r → R) :
    tateExtension r act ψ (fun i => c i - d i) =
      tateExtension r act ψ c - tateExtension r act ψ d := by
  simp only [ext_eq, sub_smul', Finset.sum_sub_distrib]

theorem ext_add {r : Nat} (ψ : (Fin r → Int) → M) (c d : Fin r → R) :
    tateExtension r act ψ (fun i => c i + d i) =
      tateExtension r act ψ c + tateExtension r act ψ d := by
  simp only [ext_eq, act.add_smul, Finset.sum_add_distrib]

theorem ext_lmul {r : Nat} (ψ : (Fin r → Int) → M) (a : R) (c : Fin r → R) :
    tateExtension r act ψ (fun i => a * c i) = act.smul a (tateExtension r act ψ c) := by
  simp only [ext_eq, act.mul_smul, smul_sum']

theorem key {r l : Nat} (ψ : (Fin r → Int) → M) (hR : IsLAdicRing R l)
    (hZ : IsZLinear act ψ) (hS : IsLSaturated r l act ψ)
    (c : Fin r → R) (y : M) (h : tateExtension r act ψ c = act.smul (l : R) y) :
    ∃ c' : Fin r → R, ∀ i, c i = (l : R) * c' i := by
  choose a q hq using fun i => hR.residue_decomp (c i)
  have hc : c = fun i => (a i : R) + (l : R) * q i := funext hq
  rw [hc, ext_add, ext_lmul] at h
  have hψ : ψ a = tateExtension r act ψ (fun i => (a i : R)) := by
    rw [hZ a, ext_eq, sumFinM_eq]
  have h2 : ψ a = act.smul (l : R) (y - tateExtension r act ψ q) := by
    rw [hψ, smul_sub', ← h]; abel
  have hd := hS a ⟨_, h2⟩
  choose b hb using hd
  refine ⟨fun i => (b i : R) + q i, fun i => ?_⟩
  rw [hq i, hb i]; push_cast; ring

end act

end OMA.P_mo_377305

namespace OMA.P_mo_377305
open OMA.S_mo_377305

theorem pext {l : Nat} {x y : S_mo_377305.PadicInt l} (h : ∀ n, x.digit n = y.digit n) : x = y := by
  cases x; cases y
  simp only [S_mo_377305.PadicInt.mk.injEq]
  exact funext h

theorem castpow (l n : Nat) : ((l ^ (n + 1) : Nat) : Int) = (l : Int) * ((l ^ n : Nat) : Int) := by
  push_cast; ring

theorem digit0 {l : Nat} (x : S_mo_377305.PadicInt l) : x.digit 0 = 0 := by
  have := x.bound 0
  simp at this
  omega

theorem scaleLPow_digit {l : Nat} (hl : 1 ≤ l) (q : S_mo_377305.PadicInt l) :
    ∀ n k, k < n → (S_mo_377305.PadicInt.scaleLPow l hl n q).digit k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ j =>
      show (l : Int) * (S_mo_377305.PadicInt.scaleLPow l hl n q).digit j = 0
      rw [ih j (by omega), mul_zero]

theorem dvd_d1 {l : Nat} (x : S_mo_377305.PadicInt l) :
    ∀ n, (l : Int) ∣ x.digit (n + 1) - x.digit 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := x.compat (n + 1)
    rw [castpow] at h
    have : x.digit (n + 1 + 1) - x.digit 1 =
      (x.digit (n + 1 + 1) - x.digit (n + 1)) + (x.digit (n + 1) - x.digit 1) := by ring
    rw [this]
    exact dvd_add (dvd_trans (dvd_mul_right _ _) h) ih

end OMA.P_mo_377305

open OMA.S_mo_377305 OMA.P_mo_377305 in
/-- Residue decomposition plus saturation gives l-divisibility of kernel coefficients, iterated to Hausdorff vanishing; explicit kernel/test vectors for E^g → E; digit-level computations for the inverse-limit ring. -/
theorem OMA.solution : type_of% @OMA.S_mo_377305.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r l R M _ _ act ψ hR hT hZ hS
    refine ⟨?_, fun c y h => ?_⟩
    · intro c₁ c₂ h
      have h0 : tateExtension r act ψ (fun i => c₁ i - c₂ i) = 0 := by
        rw [ext_sub, h, sub_self]
      have hall : ∀ n : Nat, ∃ d : Fin r → R, (∀ i, c₁ i - c₂ i = (l : R) ^ n * d i) ∧
          tateExtension r act ψ d = 0 := by
        intro n
        induction n with
        | zero => exact ⟨_, fun i => by simp, h0⟩
        | succ n ih =>
          obtain ⟨d, hd, hd0⟩ := ih
          obtain ⟨d', hd'⟩ := key act ψ hR hZ hS d 0 (by rw [hd0, smul_zero'])
          have hd'' : d = fun i => (l : R) * d' i := funext hd'
          refine ⟨d', fun i => ?_, ?_⟩
          · rw [hd i, hd' i]; ring
          · apply hT
            rw [← ext_lmul, ← hd'', hd0]
      funext i
      have : c₁ i - c₂ i = 0 := hR.l_hausdorff _ (fun n => by
        obtain ⟨d, hd, -⟩ := hall n
        exact ⟨d i, hd i⟩)
      exact sub_eq_zero.mp this
    · obtain ⟨c', hc'⟩ := key act ψ hR hZ hS c y h
      exact fun i => ⟨c' i, hc' i⟩
  · intro g R _ hg h1
    have i0 : 0 < g := by omega
    refine ⟨fun c₁ c₂ h => ?_, fun f => ?_⟩
    · funext i
      have := congrArg Prod.fst (congrFun h (fun j => if j = i then ((1 : R), (0 : R)) else (0, 0)))
      simp only [projTateMap, sumFinR_eq] at this
      simpa [apply_ite Prod.fst] using this
    · let j0 : Fin g := ⟨0, by omega⟩
      let j1 : Fin g := ⟨1, by omega⟩
      have hne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      by_cases hz : (f j0 : R) = 0 ∧ (f j1 : R) = 0
      · refine ⟨fun j => if j = j0 then ((1 : R), (0 : R)) else (0, 0), ⟨j0, ?_⟩, ?_⟩
        · simp [h1]
        · simp only [projTateMap, sumFinR_eq]
          simp [apply_ite Prod.fst, apply_ite Prod.snd, hz.1]
      · let w : Fin g → R := fun j => (if j = j0 then (f j1 : R) else 0) +
          (if j = j1 then -(f j0 : R) else 0)
        refine ⟨fun j => (w j, w j), ?_, ?_⟩
        · by_cases h1' : (f j1 : R) = 0
          · refine ⟨j1, ?_⟩
            have : (f j0 : R) ≠ 0 := fun h => hz ⟨h, h1'⟩
            simp [w, hne.symm, this]
          · refine ⟨j0, ?_⟩
            simp [w, hne, h1']
        · simp only [projTateMap, sumFinR_eq, w, mul_add, Finset.sum_add_distrib, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          simp only [Prod.mk.injEq]
          constructor <;> ring
  · intro l hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x h
      apply pext
      intro n
      have := congrArg (fun z => S_mo_377305.PadicInt.digit z (n + 1)) h
      change (l : Int) * x.digit n = 0 at this
      have hl' : (l : Int) ≠ 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left hl'
    · intro x h
      apply pext
      intro k
      obtain ⟨q, hq⟩ := h (k + 1)
      rw [hq, scaleLPow_digit _ q (k + 1) k (by omega)]
      rfl
    · intro x
      have hlpos : (0 : Int) < l := by omega
      let D : Nat → Int := fun n => (x.digit (n + 1) - x.digit 1) / (l : Int)
      have hD : ∀ n, (l : Int) * D n = x.digit (n + 1) - x.digit 1 := fun n =>
        Int.mul_ediv_cancel' (dvd_d1 x n)
      have hP : ∀ n : Nat, (0 : Int) < ((l ^ n : Nat) : Int) := fun n => by
        have := Nat.pow_pos (n := n) (show 0 < l by omega)
        exact_mod_cast this
      let q : S_mo_377305.PadicInt l :=
        { digit := fun n => D n % ((l ^ n : Nat) : Int)
          bound := fun n => ⟨Int.emod_nonneg _ (hP n).ne', Int.emod_lt_of_pos _ (hP n)⟩
          compat := fun n => by
            have h1 : D (n + 1) % ((l ^ (n + 1) : Nat) : Int) ≡ D (n + 1) [ZMOD ((l ^ n : Nat) : Int)] := by
              exact Int.ModEq.of_dvd (by rw [castpow]; exact dvd_mul_left _ _) (Int.mod_modEq _ _)
            have h2 : D n % ((l ^ n : Nat) : Int) ≡ D n [ZMOD ((l ^ n : Nat) : Int)] :=
              Int.mod_modEq _ _
            have h3 : ((l ^ n : Nat) : Int) ∣ D (n + 1) - D n := by
              have hc := x.compat (n + 1)
              rw [castpow] at hc
              have : x.digit (n + 1 + 1) - x.digit (n + 1) = (l : Int) * (D (n + 1) - D n) := by
                rw [mul_sub, hD, hD]; ring
              rw [this] at hc
              exact (mul_dvd_mul_iff_left (show (l : Int) ≠ 0 by omega)).mp hc
            have h4 : D (n + 1) ≡ D n [ZMOD ((l ^ n : Nat) : Int)] :=
              (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr h3))
            exact (Int.ModEq.dvd (h2.trans (h4.symm.trans h1.symm)))  }
      refine ⟨q, pext fun n => ?_⟩
      cases n with
      | zero =>
        rw [digit0]
        show (0 : Int) = (_ + _) % ((l ^ 0 : Nat) : Int)
        simp
      | succ m =>
        show x.digit (m + 1) = (x.digit 1 % ((l ^ (m + 1) : Nat) : Int) +
          (l : Int) * (D m % ((l ^ m : Nat) : Int))) % ((l ^ (m + 1) : Nat) : Int)
        have hb := x.bound (m + 1)
        have e1 : (l : Int) * (D m % ((l ^ m : Nat) : Int)) = ((l : Int) * D m) % ((l ^ (m + 1) : Nat) : Int) := by
          rw [castpow, Int.mul_emod_mul_of_pos _ _ hlpos]
        rw [e1, ← Int.add_emod, hD]
        have : x.digit 1 + (x.digit (m + 1) - x.digit 1) = x.digit (m + 1) := by ring
        rw [this, Int.emod_eq_of_lt hb.1 hb.2]
    · intro a
      have hlpos : (0 : Int) < l := by omega
      constructor
      · rintro ⟨q, hq⟩
        have := congrArg (fun z => S_mo_377305.PadicInt.digit z 1) hq
        change a % ((l ^ 1 : Nat) : Int) = (l : Int) * q.digit 0 at this
        rw [digit0, mul_zero] at this
        simp at this
        exact this
      · rintro ⟨b, rfl⟩
        refine ⟨S_mo_377305.PadicInt.ofInt l (by omega) b, pext fun n => ?_⟩
        cases n with
        | zero => show _ % ((l ^ 0 : Nat) : Int) = 0; simp
        | succ m =>
          show ((l : Int) * b) % ((l ^ (m + 1) : Nat) : Int) = (l : Int) * (b % ((l ^ m : Nat) : Int))
          rw [castpow, Int.mul_emod_mul_of_pos _ _ hlpos]

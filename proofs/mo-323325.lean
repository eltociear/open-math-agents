import OMAStatements.S_mo_323325
import Mathlib

namespace OMA.P_mo_323325
open OMA.S_mo_323325

noncomputable def idx {I : Type} (g : I → I) (r y : I) : ℕ := sInf {n | g^[n] r = y}

theorem idx_spec {I : Type} (g : I → I) (r y : I) (h : ∃ n, g^[n] r = y) :
    g^[idx g r y] r = y :=
  Nat.sInf_mem (s := {n | g^[n] r = y}) h

theorem idx_le {I : Type} (g : I → I) (r y : I) (n : ℕ) (h : g^[n] r = y) : idx g r y ≤ n :=
  Nat.sInf_le (s := {n | g^[n] r = y}) h

theorem iter_shift {I : Type} (g : I → I) (r : I) (p q t : ℕ) (h : g^[p] r = g^[q] r) :
    g^[t + p] r = g^[t + q] r := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

theorem core {I : Type} (g : I → I) (r y : I) (a m p : ℕ) (ha : g^[a] r = y)
    (hamin : ∀ n, g^[n] r = y → a ≤ n) (hm : g^[m] r = g y) (hp : g^[p] r = g (g y))
    (hma : m < a) (hpm : p ≤ m) : False := by
  have e : g^[p] r = g^[m + 1] r := by rw [hp, Function.iterate_succ_apply', hm]
  have e2 := iter_shift g r p (m + 1) (a - (m + 1)) e
  have e3 : a - (m + 1) + (m + 1) = a := by omega
  rw [e3, ha] at e2
  have := hamin _ e2
  omega

noncomputable def col {I : Type} (g : I → I) (r y : I) : Fin 3 :=
  if idx g r (g y) ≤ idx g r y then 2 else if idx g r y % 2 = 0 then 0 else 1

theorem col_valid {I : Type} (g : I → I) (r y : I) (hy : ∃ n, g^[n] r = y) (hne : g y ≠ y) :
    col g r (g y) ≠ col g r y := by
  unfold col
  have ha := idx_spec g r y hy
  have hga : g^[idx g r y + 1] r = g y := by rw [Function.iterate_succ_apply', ha]
  have hm := idx_spec g r (g y) ⟨_, hga⟩
  have hmle := idx_le g r (g y) _ hga
  have hgga : g^[idx g r (g y) + 1] r = g (g y) := by rw [Function.iterate_succ_apply', hm]
  have hp := idx_spec g r (g (g y)) ⟨_, hgga⟩
  by_cases hc : idx g r (g y) ≤ idx g r y
  · have hma : idx g r (g y) < idx g r y := by
      rcases Nat.lt_or_ge (idx g r (g y)) (idx g r y) with h | h
      · exact h
      · exfalso
        apply hne
        have e : idx g r (g y) = idx g r y := le_antisymm hc h
        rw [e] at hm
        exact hm.symm.trans ha
    have hnc : ¬ idx g r (g (g y)) ≤ idx g r (g y) := fun hpm =>
      core g r y _ _ _ ha (fun n hn => idx_le g r y n hn) hm hp hma hpm
    simp only [if_pos hc, if_neg hnc]
    split_ifs <;> decide
  · simp only [if_neg hc]
    split_ifs <;> first | decide | (exfalso; omega)

def rot (k : ℕ) (a : Fin 3) : Fin 3 := ⟨(a.val + k) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem rot_ne (k : ℕ) (a : Fin 3) : rot (k + 1) a ≠ rot k a := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := a.isLt
  simp only [rot] at h1
  omega

theorem rot_zero_inj (a b : Fin 3) (h : rot 0 a = rot 0 b) : a = b := by
  have h1 := congrArg Fin.val h
  have h2 := a.isLt
  have h3 := b.isLt
  simp only [rot, Nat.add_zero] at h1
  exact Fin.ext (by omega)

theorem extend {I : Type} (g : I → I) (S : Set I) (cS : I → Fin 3)
    (hcl : ∀ y ∈ S, g y ∈ S) (hv : ∀ y ∈ S, g y ≠ y → cS (g y) ≠ cS y)
    (hit : ∀ y, ∃ n, g^[n] y ∈ S) :
    ∃ c : I → Fin 3, ∀ i, g i ≠ i → c (g i) ≠ c i := by
  have hex : ∃ d : I → ℕ, (∀ y, g^[d y] y ∈ S) ∧ (∀ y n, g^[n] y ∈ S → d y ≤ n) :=
    ⟨fun y => sInf {n | g^[n] y ∈ S},
      fun y => Nat.sInf_mem (s := {n | g^[n] y ∈ S}) (hit y),
      fun y n h => Nat.sInf_le (s := {n | g^[n] y ∈ S}) h⟩
  obtain ⟨d, hd, hdle⟩ := hex
  refine ⟨fun y => rot (d y) (cS (g^[d y] y)), fun y hne => ?_⟩
  show rot (d (g y)) (cS (g^[d (g y)] (g y))) ≠ rot (d y) (cS (g^[d y] y))
  rcases Nat.eq_zero_or_pos (d y) with h0 | hpos
  · have hyS : y ∈ S := by
      have := hd y
      rw [h0] at this
      exact this
    have h0' : d (g y) = 0 := Nat.le_zero.mp (hdle (g y) 0 (hcl y hyS))
    rw [h0, h0']
    intro h
    exact hv y hyS hne (rot_zero_inj _ _ h)
  · obtain ⟨k, hk⟩ : ∃ k, d y = k + 1 := ⟨d y - 1, by omega⟩
    have e1 : g^[k] (g y) ∈ S := by
      have := hd y
      rw [hk, Function.iterate_succ_apply] at this
      exact this
    have hk' : d (g y) = k := by
      apply le_antisymm (hdle (g y) k e1)
      by_contra hlt
      have h2 : g^[d (g y) + 1] y ∈ S := by
        rw [Function.iterate_succ_apply]; exact hd (g y)
      have := hdle y _ h2
      omega
    rw [hk, hk', Function.iterate_succ_apply]
    exact (rot_ne k _).symm

def orbSetoid {I : Type} (g : I → I) : Setoid I where
  r y z := ∃ a b, g^[a] y = g^[b] z
  iseqv :=
    { refl := fun y => ⟨0, 0, rfl⟩
      symm := by
        rintro y z ⟨a, b, h⟩
        exact ⟨b, a, h.symm⟩
      trans := by
        rintro y z w ⟨a, b, h⟩ ⟨c, e, h'⟩
        refine ⟨c + a, b + e, ?_⟩
        calc g^[c + a] y = g^[c] (g^[a] y) := Function.iterate_add_apply _ _ _ _
          _ = g^[c] (g^[b] z) := by rw [h]
          _ = g^[b] (g^[c] z) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
          _ = g^[b] (g^[e] w) := by rw [h']
          _ = g^[b + e] w := (Function.iterate_add_apply _ _ _ _).symm }

theorem katetov {I : Type} (g : I → I) :
    ∃ c : I → Fin 3, ∀ i, g i ≠ i → c (g i) ≠ c i := by
  have hex : ∃ rep : I → I, (∀ y, ∃ a b, g^[a] (rep y) = g^[b] y) ∧ (∀ y, rep (g y) = rep y) := by
    refine ⟨fun y => (Quotient.mk (orbSetoid g) y).out, fun y => ?_, fun y => ?_⟩
    · exact Quotient.exact (Quotient.out_eq (Quotient.mk (orbSetoid g) y))
    · have e : Quotient.mk (orbSetoid g) (g y) = Quotient.mk (orbSetoid g) y :=
        Quotient.sound ⟨0, 1, rfl⟩
      show (Quotient.mk (orbSetoid g) (g y)).out = (Quotient.mk (orbSetoid g) y).out
      rw [e]
  obtain ⟨rep, hrep, hrepg⟩ := hex
  have hrepit : ∀ b y, rep (g^[b] y) = rep y := by
    intro b
    induction b with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply, ih, hrepg]
  apply extend g {y | ∃ n, g^[n] (rep y) = y} (fun y => col g (rep y) y)
  · rintro y ⟨n, hn⟩
    exact ⟨n + 1, by rw [hrepg, Function.iterate_succ_apply', hn]⟩
  · intro y hy hne
    show col g (rep (g y)) (g y) ≠ col g (rep y) y
    rw [hrepg]
    exact col_valid g (rep y) y hy hne
  · intro y
    obtain ⟨a, b, h⟩ := hrep y
    refine ⟨b, ?_⟩
    show ∃ n, g^[n] (rep (g^[b] y)) = g^[b] y
    exact ⟨a, by rw [hrepit]; exact h⟩

theorem rk {I : Type} (U : UltrafilterData I) (g : I → I)
    (h : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) : U.U (fun i => g i = i) := by
  obtain ⟨c, hc⟩ := katetov g
  have key : ∀ j : Fin 3, U.U (fun i => c i = j) → U.U (fun i => g i = i) := by
    intro j hj
    have h2 := U.inter hj (h _ hj)
    refine U.upward (fun i hi => ?_) h2
    have a1 : c i = j := hi.1
    have a2 : c (g i) = j := hi.2
    by_contra hne
    exact hc i hne (a2.trans a1.symm)
  rcases U.ultra (fun i => c i = 0) with h0 | h0
  · exact key 0 h0
  rcases U.ultra (fun i => c i = 1) with h1 | h1
  · exact key 1 h1
  rcases U.ultra (fun i => c i = 2) with h2 | h2
  · exact key 2 h2
  exfalso
  apply U.empty
  refine U.upward (fun i hi => ?_) (U.inter (U.inter h0 h1) h2)
  have b0 : ¬ c i = 0 := hi.1.1
  have b1 : ¬ c i = 1 := hi.1.2
  have b2 : ¬ c i = 2 := hi.2
  have all : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases all (c i) with e | e | e
  · exact b0 e
  · exact b1 e
  · exact b2 e

theorem part3 {I V : Type} (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hP : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hF : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  obtain ⟨h, hh⟩ := Quotient.exists_rep (s := ultSetoid I I U) (kI (ultGen U))
  have hpush : ∀ P : I → Prop, U.U P → U.U (fun i => P (h i)) := by
    intro P hPU
    have h1 : ultPred U P (ultGen U) := ⟨id, rfl, hPU⟩
    obtain ⟨g', hg', hU⟩ := hP P _ h1
    rw [← hh] at hg'
    have he : U.U (fun i => g' i = h i) := Quotient.exact hg'
    refine U.upward (fun i hi => ?_) (U.inter he hU)
    have a : g' i = h i := hi.1
    have b : P (g' i) := hi.2
    rw [← a]
    exact b
  have hid : U.U (fun i => h i = i) := rk U h hpush
  have hgen : kI (ultGen U) = ultGen U := by
    rw [← hh]
    exact Quotient.sound hid
  refine ⟨hgen, fun y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := ultSetoid I V U) y
  have e : ultFunc U f (ultGen U) = Quotient.mk (ultSetoid I V U) f := rfl
  rw [← e, hF, hgen]

end OMA.P_mo_323325

open OMA.S_mo_323325 OMA.P_mo_323325 in
/-- The three-colouring is built by colouring a chosen forward orbit in each grand-orbit class by parity (with a third colour where the cycle closes) and extending along distance to it; the colour class in the ultrafilter forces the map to fix almost every point, so the generator and hence every element is fixed. -/
theorem OMA.solution : type_of% @OMA.S_mo_323325.main := by
  refine ⟨fun g => katetov g, fun U g h => rk U g h, fun U k kI hP hF => part3 U k kI hP hF,
    fun U e hP hF => (part3 U e e hP hF).2⟩

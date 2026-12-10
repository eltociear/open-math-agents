import OMAStatements.S_mo_503772
import Mathlib

namespace OMA.Sol503772
open OMA.S_mo_503772

variable {kappa : Type} {O : StrictLinOrder kappa}

def initT {n : Nat} (t : IncTuple O (n + 1)) : IncTuple O n :=
  ⟨fun i => t.val i.castSucc, fun i j h => t.strictMono _ _ (by simpa using h)⟩

theorem initT_below {n : Nat} (t : IncTuple O (n + 1)) :
    TupleBelow (t.val (Fin.last n)) (initT t) :=
  fun i => t.strictMono _ _ (by simp)

def snocT {n : Nat} (s : IncTuple O n) (α : kappa) (hs : TupleBelow α s) :
    IncTuple O (n + 1) :=
  ⟨Fin.snoc s.val α, by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => simp at hij
      | cast i' => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hs i'
    | cast j' =>
      induction i using Fin.lastCases with
      | last => simp at hij; omega
      | cast i' =>
        simp only [Fin.snoc_castSucc]
        exact s.strictMono _ _ (by simpa using hij)⟩

theorem snoc_init {n : Nat} (t : IncTuple O (n + 1)) :
    snocT (initT t) (t.val (Fin.last n)) (initT_below t) = t := by
  cases t with
  | mk val sm =>
    simp only [snocT, initT, IncTuple.mk.injEq]
    exact Fin.snoc_init_self val

theorem step_min (I : Ideal kappa) (m : Nat) (J : (kappa -> Prop) -> Prop)
    (IH : ∀ S, IdealPos J S → HasMinCoordProp O I.mem (m + 1) S) (A : kappa -> Prop)
    (hA : IdealPos (listIdeal O (m + 2) J) A) : HasMinCoordProp O I.mem (m + 2) A := by
  intro c
  let L : LocalList O (m + 2) := fun α s hs => c (snocT s α hs)
  have : ∃ b, ¬ J (coherenceSet A L b) := by
    by_contra h
    push Not at h
    exact hA ⟨L, h⟩
  obtain ⟨b, hb⟩ := this
  obtain ⟨D, hDS, hDpos, g, hg⟩ := IH _ hb b
  refine ⟨D, fun x hx => (hDS x hx).1, hDpos, g, ?_⟩
  intro t ht
  have hα := hDS _ (ht (Fin.last _))
  have e : c t = b (initT t) := by
    rw [hα.2 (initT t) (initT_below t)]
    show c t = c (snocT (initT t) (t.val (Fin.last _)) (initT_below t))
    rw [snoc_init]
  rw [e, hg (initT t) (fun i => ht _)]
  rfl

theorem step_hom (I : Ideal kappa) (m : Nat) (J : (kappa -> Prop) -> Prop)
    (IH : ∀ S, IdealPos J S → HasHomProp O I.mem (m + 1) S) (A : kappa -> Prop)
    (hA : IdealPos (listIdeal O (m + 2) J) A) : HasHomProp O I.mem (m + 2) A := by
  intro c
  let L : LocalList O (m + 2) := fun α s hs => c (snocT s α hs)
  have : ∃ b, ¬ J (coherenceSet A L b) := by
    by_contra h
    push Not at h
    exact hA ⟨L, h⟩
  obtain ⟨b, hb⟩ := this
  obtain ⟨D, i, hDS, hDpos, hh⟩ := IH _ hb b
  refine ⟨D, i, fun x hx => (hDS x hx).1, hDpos, ?_⟩
  intro t ht
  have hα := hDS _ (ht (Fin.last _))
  have e : c t = b (initT t) := by
    rw [hα.2 (initT t) (initT_below t)]
    show c t = c (snocT (initT t) (t.val (Fin.last _)) (initT_below t))
    rw [snoc_init]
  rw [e, hh (initT t) (fun i => ht _)]

theorem hom_to_min (I : (kappa -> Prop) -> Prop) (n : Nat) (A : kappa -> Prop)
    (h : HasHomProp O I n A) : HasMinCoordProp O I n A := by
  intro c
  obtain ⟨D, i, hs, hp, hh⟩ := h c
  exact ⟨D, hs, hp, fun _ => i, fun t ht => hh t ht⟩

theorem iter_min (I : Ideal kappa) (m : Nat) : ∀ A : kappa -> Prop,
    IdealPos (iterMinIdeal O I.mem (m + 1)) A → HasMinCoordProp O I.mem (m + 1) A := by
  induction m with
  | zero =>
    intro A hA c
    by_contra hne
    apply hA
    refine ⟨c, fun B hB hdep => ?_⟩
    by_contra hIB
    exact hne ⟨B, hB, hIB, hdep⟩
  | succ m ih =>
    intro A hA
    exact step_min I m _ ih A hA

theorem iter_hom (I : Ideal kappa) (m : Nat) : ∀ A : kappa -> Prop,
    IdealPos (iterHomIdeal O I.mem (m + 1)) A → HasHomProp O I.mem (m + 1) A := by
  induction m with
  | zero =>
    intro A hA c
    by_contra hne
    apply hA
    refine ⟨c, fun B i hB hh => ?_⟩
    by_contra hIB
    exact hne ⟨B, i, hB, hIB, hh⟩
  | succ m ih =>
    intro A hA
    exact step_hom I m _ ih A hA

def tup3 (a b c : Nat) (h1 : a < b) (h2 : b < c) : IncTuple natOrder 3 :=
  ⟨![a, b, c], by
    intro i j h
    show _ < _
    fin_cases i <;> fin_cases j <;> simp_all <;> omega⟩

def tup2 (a b : Nat) (h1 : a < b) : IncTuple natOrder 2 :=
  ⟨![a, b], by
    intro i j h
    show _ < _
    fin_cases i <;> fin_cases j <;> simp_all⟩

end OMA.Sol503772

open OMA.Sol503772 in
/-- Operator facts are direct; the ineffability implications go by induction on n, coloring
[kappa]^(n+1) through the list L_alpha(t) = c(t ++ alpha) and restricting to the coherence set;
the Nat witnesses are checked on explicit tuples. -/
theorem OMA.solution : type_of% @OMA.S_mo_503772.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kappa O I A hA
    refine ⟨⟨fun _ => true, fun B hB _ => I.downward A B hB hA⟩,
      fun k => ⟨fun _ => true, fun B _ hB _ => I.downward A B hB hA⟩,
      fun k => ⟨fun _ _ _ => true, fun b => I.downward A _ (fun x hx => hx.1) hA⟩⟩
  · intro kappa O I J hIJ
    refine ⟨fun A ⟨f, hf⟩ => ⟨f, fun B hB hd => hIJ _ (hf B hB hd)⟩,
      fun k A ⟨f, hf⟩ => ⟨f, fun B i hB hh => hIJ _ (hf B i hB hh)⟩,
      fun k A ⟨L, hL⟩ => ⟨L, fun b => hIJ _ (hL b)⟩⟩
  · intro kappa O I A B hBA
    refine ⟨fun ⟨f, hf⟩ => ⟨f, fun B' hB' hd => hf B' (fun x hx => hBA x (hB' x hx)) hd⟩,
      fun k ⟨f, hf⟩ => ⟨f, fun B' i hB' hh => hf B' i (fun x hx => hBA x (hB' x hx)) hh⟩,
      fun k ⟨L, hL⟩ => ⟨L, fun b => I.downward _ _ (fun x hx => ⟨hBA x hx.1, hx.2⟩) (hL b)⟩⟩
  · intro kappa O I hpos
    have h := iter_hom (O := O) I 1 (fun _ => True) hpos
    exact ⟨h, hom_to_min _ _ _ h⟩
  · intro kappa O I n A hn hA
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact iter_min I m A hA
  · intro kappa O I n A hn hA
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := iter_hom I m A hA
    exact ⟨h, hom_to_min _ _ _ h⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨N, hN⟩
      have := hN (2 * N + 2) (by show (2 * N + 2) % 2 = 0; omega)
      omega
    · intro i hi
      have h0 := hi (tup3 0 1 2 (by decide) (by decide)) (fun _ => trivial)
      have h1 := hi (tup3 1 2 3 (by decide) (by decide)) (fun _ => trivial)
      rw [← h1] at h0
      exact absurd h0 (by decide)
    · intro t ht
      exact decide_eq_true (ht _)
    · rintro ⟨g, hg⟩
      have h0 := hg (tup2 0 1 (by decide)) (fun _ => trivial)
      have h1 := hg (tup2 0 2 (by decide)) (fun _ => trivial)
      change false = g 0 at h0
      change true = g 0 at h1
      rw [← h1] at h0
      exact absurd h0 (by decide)
    · intro t ht
      exact decide_eq_true (ht _)

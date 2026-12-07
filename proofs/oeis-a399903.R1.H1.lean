import OMAReductions.R_oeis_a399903_R1
import Mathlib

namespace GH399903
open OMA.S_oeis_a399903
open Classical

def Roomy (P : Set ℕ) : Prop := ∀ s k M : ℕ, ∃ x, M < x ∧ s + x ∉ P ∧ s + x + k ∉ P

noncomputable def tgt (l : List ℕ) : ℕ :=
  if h : ∃ x, 0 < x ∧ x ∉ l then Nat.find h else 0

noncomputable def hlp (P : Set ℕ) (l : List ℕ) (k : ℕ) : ℕ :=
  if h : ∃ x, 0 < x ∧ x ∉ l ∧ x ≠ k ∧ l.sum + x ∉ P ∧ l.sum + x + k ∉ P then Nat.find h else 0

lemma tgt_spec (l : List ℕ) :
    (0 < tgt l ∧ tgt l ∉ l) ∧ ∀ x, 0 < x → x ∉ l → tgt l ≤ x := by
  have h : ∃ x, 0 < x ∧ x ∉ l := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (l.toFinset ∪ {0})
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hx
    exact ⟨x, Nat.pos_of_ne_zero hx.2, hx.1⟩
  unfold tgt
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun x hx hxl => Nat.find_min' h ⟨hx, hxl⟩⟩

lemma hlp_spec {P : Set ℕ} (hP : Roomy P) (l : List ℕ) (k : ℕ) :
    (0 < hlp P l k ∧ hlp P l k ∉ l ∧ hlp P l k ≠ k ∧ l.sum + hlp P l k ∉ P ∧
      l.sum + hlp P l k + k ∉ P) ∧
    ∀ x, (0 < x ∧ x ∉ l ∧ x ≠ k ∧ l.sum + x ∉ P ∧ l.sum + x + k ∉ P) → hlp P l k ≤ x := by
  have h : ∃ x, 0 < x ∧ x ∉ l ∧ x ≠ k ∧ l.sum + x ∉ P ∧ l.sum + x + k ∉ P := by
    obtain ⟨x, hx, h1, h2⟩ := hP l.sum k ((l.toFinset ∪ {k}).sup id)
    have hb : ∀ y ∈ l.toFinset ∪ {k}, y ≤ (l.toFinset ∪ {k}).sup id :=
      fun y hy => Finset.le_sup (f := id) hy
    refine ⟨x, by omega, ?_, ?_, h1, h2⟩
    · intro hxl
      have := hb x (by simp [hxl])
      omega
    · intro hxk
      have := hb x (by simp [hxk])
      omega
  unfold hlp
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun x hx => Nat.find_min' h hx⟩

noncomputable def step (P : Set ℕ) (l : List ℕ) : List ℕ :=
  if l.sum + tgt l ∈ P then l ++ [hlp P l (tgt l), tgt l] else l ++ [tgt l]

noncomputable def L (P : Set ℕ) (b : ℕ) : List ℕ := (step P)^[b] []

noncomputable def row (P : Set ℕ) (c : ℕ) : ℕ := (L P (c + 1)).getD c 0

lemma L_succ (P : Set ℕ) (b : ℕ) : L P (b + 1) = step P (L P b) := by
  unfold L
  rw [Function.iterate_succ_apply']

lemma step_prefix (P : Set ℕ) (l : List ℕ) : l <+: step P l := by
  unfold step
  split_ifs <;> exact List.prefix_append _ _

lemma step_length (P : Set ℕ) (l : List ℕ) : l.length < (step P l).length := by
  unfold step
  split_ifs <;> simp

lemma L_length (P : Set ℕ) (b : ℕ) : b ≤ (L P b).length := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [L_succ]
    have := step_length P (L P b)
    omega

lemma L_prefix (P : Set ℕ) (b n : ℕ) : L P b <+: L P (b + n) := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    rw [← add_assoc, L_succ]
    exact ih.trans (step_prefix P _)

lemma L_get (P : Set ℕ) (b c : ℕ) (h : c < (L P b).length) :
    (L P b)[c]? = some (row P c) := by
  have h1 : c < (L P (c + 1)).length := L_length P (c + 1)
  obtain ⟨t, ht⟩ := L_prefix P b (c + 1)
  obtain ⟨t', ht'⟩ := L_prefix P (c + 1) b
  rw [add_comm (c + 1) b] at ht'
  have e1 : (L P (b + (c + 1)))[c]? = (L P b)[c]? := by
    rw [← ht, List.getElem?_append_left h]
  have e2 : (L P (b + (c + 1)))[c]? = (L P (c + 1))[c]? := by
    rw [← ht', List.getElem?_append_left h1]
  unfold row
  rw [← e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rfl

lemma L_eq (P : Set ℕ) (b : ℕ) : L P b = (List.range (L P b).length).map (row P) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < (L P b).length
  · rw [L_get P b i h]
    simp [h]
  · simp [h]

lemma sum_eq (f : ℕ → ℕ) (c : ℕ) : ((List.range c).map f).sum = (Finset.range c).sum f := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma L_sum (P : Set ℕ) (b : ℕ) : (L P b).sum = (Finset.range (L P b).length).sum (row P) := by
  conv_lhs => rw [L_eq P b]
  exact sum_eq _ _

lemma L_mem (P : Set ℕ) (b x : ℕ) : x ∉ L P b ↔ ∀ j < (L P b).length, row P j ≠ x := by
  conv_lhs => rw [L_eq P b]
  simp

lemma L_nodup {P : Set ℕ} (hP : Roomy P) (b : ℕ) : (L P b).Nodup := by
  induction b with
  | zero => simp [L]
  | succ b ih =>
    rw [L_succ]
    unfold step
    have ht := (tgt_spec (L P b)).1
    have hh := (hlp_spec hP (L P b) (tgt (L P b))).1
    split_ifs
    · rw [List.nodup_append]
      refine ⟨ih, by simp [hh.2.2.1], ?_⟩
      intro a ha c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact fun e => hh.2.1 (e ▸ ha)
      · exact fun e => ht.2 (e ▸ ha)
    · rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact fun e => ht.2 (e ▸ ha)

lemma row_inj {P : Set ℕ} (hP : Roomy P) : Function.Injective (row P) := by
  intro c1 c2 h
  set b := c1 + c2 + 1
  have hl := L_length P b
  have h1 : c1 < (L P b).length := by omega
  have h2 : c2 < (L P b).length := by omega
  have e1 := L_get P b c1 h1
  have e2 := L_get P b c2 h2
  rw [List.getElem?_eq_getElem h1] at e1
  rw [List.getElem?_eq_getElem h2] at e2
  have : (L P b)[c1] = (L P b)[c2] := by
    simp only [Option.some.injEq] at e1 e2
    rw [e1, e2, h]
  exact (List.Nodup.getElem_inj_iff (L_nodup hP b)).1 this

lemma row_main {P : Set ℕ} (hP : Roomy P) (rows : ℕ → ℕ → ℕ) (r : ℕ)
    (hrow : rows r = row P) (hav : ∀ v, Available rows r v ↔ v ∉ P) (b : ℕ) :
    ∃ k, IsLeast {x | Fresh (rows r) (L P b).length x} k ∧
      (Available rows r (sumPrefix rows r (L P b).length + k) →
        rows r (L P b).length = k ∧ (L P (b + 1)).length = (L P b).length + 1) ∧
      (¬ Available rows r (sumPrefix rows r (L P b).length + k) →
        IsLeast {x | Helper rows r (L P b).length k x} (rows r (L P b).length) ∧
          rows r ((L P b).length + 1) = k ∧ (L P (b + 1)).length = (L P b).length + 2) := by
  simp only [Helper, Fresh, hav, sumPrefix, hrow, not_not]
  have ht := tgt_spec (L P b)
  have hh := hlp_spec hP (L P b) (tgt (L P b))
  simp only [L_mem] at ht
  simp only [L_sum, L_mem] at hh
  refine ⟨tgt (L P b), ⟨ht.1, fun x hx => ht.2 x hx.1 hx.2⟩, ?_, ?_⟩
  · intro hav'
    have hs : L P (b + 1) = L P b ++ [tgt (L P b)] := by
      rw [L_succ]
      unfold step
      rw [L_sum, if_neg hav']
    have hlen : (L P (b + 1)).length = (L P b).length + 1 := by rw [hs]; simp
    refine ⟨?_, hlen⟩
    have := L_get P (b + 1) (L P b).length (by omega)
    rw [hs] at this
    simpa using this.symm
  · intro hav'
    have hs : L P (b + 1) = L P b ++ [hlp P (L P b) (tgt (L P b)), tgt (L P b)] := by
      rw [L_succ]
      unfold step
      rw [L_sum, if_pos hav']
    have hlen : (L P (b + 1)).length = (L P b).length + 2 := by rw [hs]; simp
    have g1 := L_get P (b + 1) (L P b).length (by omega)
    have g2 := L_get P (b + 1) ((L P b).length + 1) (by omega)
    rw [hs] at g1 g2
    have r1 : row P (L P b).length = hlp P (L P b) (tgt (L P b)) := by simpa using g1.symm
    have r2 : row P ((L P b).length + 1) = tgt (L P b) := by
      simpa [List.getElem?_append_right] using g2.symm
    rw [r1, r2]
    refine ⟨⟨⟨⟨hh.1.1, hh.1.2.1⟩, hh.1.2.2⟩, ?_⟩, rfl, hlen⟩
    intro x hx
    exact hh.2 x ⟨hx.1.1, hx.1.2, hx.2⟩

/-! ### sparsity of prefix sums of an injective sequence -/

lemma S_mono (f : ℕ → ℕ) : Monotone (fun c => (Finset.range c).sum f) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [Finset.sum_range_succ]

lemma S_le (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    (Finset.range a).sum f ≤ (Finset.range b).sum f := S_mono f h

lemma S_succ (f : ℕ → ℕ) (c : ℕ) :
    (Finset.range (c + 1)).sum f = (Finset.range c).sum f + f c := Finset.sum_range_succ f c

lemma sparse (f : ℕ → ℕ) (hf : Function.Injective f) (B : ℕ) :
    ∃ T, ∀ c1 c2, T ≤ (Finset.range c1).sum f → (Finset.range c1).sum f < (Finset.range c2).sum f →
      (Finset.range c1).sum f + B < (Finset.range c2).sum f := by
  have hfin : {c | f c ≤ B}.Finite :=
    (Set.finite_Iic B).preimage (hf.injOn)
  obtain ⟨C, hC⟩ := hfin.bddAbove
  refine ⟨(Finset.range (C + 1)).sum f + 1, fun c1 c2 h1 h2 => ?_⟩
  have hc1 : C + 1 < c1 := by
    by_contra hcon
    have := S_le f (not_lt.1 hcon)
    omega
  have hc12 : c1 < c2 := by
    by_contra hcon
    have := S_le f (not_lt.1 hcon)
    omega
  have hB : B < f c1 := by
    by_contra hcon
    have := hC (show c1 ∈ {c | f c ≤ B} from not_lt.1 hcon)
    omega
  have := S_le f (show c1 + 1 ≤ c2 from hc12)
  have := S_succ f c1
  omega

lemma roomy_of (f : ℕ → ℕ → ℕ) (r : ℕ) (hinj : ∀ i < r, Function.Injective (f i)) :
    Roomy {v | ∃ i < r, ∃ c, 0 < c ∧ (Finset.range c).sum (f i) = v} := by
  intro s k M
  have hsp : ∀ i, ∃ T, i < r → ∀ c1 c2, T ≤ (Finset.range c1).sum (f i) →
      (Finset.range c1).sum (f i) < (Finset.range c2).sum (f i) →
      (Finset.range c1).sum (f i) + (r + 1) * (k + 1) < (Finset.range c2).sum (f i) := by
    intro i
    by_cases hi : i < r
    · obtain ⟨T, hT⟩ := sparse (f i) (hinj i hi) ((r + 1) * (k + 1))
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose T hT using hsp
  set T0 := s + M + 1 + (Finset.range r).sum T with hT0
  have hTle : ∀ i < r, T i ≤ T0 := by
    intro i hi
    have : T i ≤ (Finset.range r).sum T :=
      Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    omega
  by_contra hcon
  have hall : ∀ j : Fin (r + 1), ∃ i : Fin r, ∃ c,
      (Finset.range c).sum (f i) = T0 + j * (k + 1) ∨
      (Finset.range c).sum (f i) = T0 + j * (k + 1) + k := by
    intro j
    by_contra hj
    apply hcon
    refine ⟨T0 + j * (k + 1) - s, by omega, ?_, ?_⟩
    · rintro ⟨i, hi, c, -, hc⟩
      exact hj ⟨⟨i, hi⟩, c, Or.inl (hc.trans (by omega))⟩
    · rintro ⟨i, hi, c, -, hc⟩
      exact hj ⟨⟨i, hi⟩, c, Or.inr (hc.trans (by omega))⟩
  choose g c hc using hall
  have key : ∀ j j' : Fin (r + 1), j < j' → g j ≠ g j' := by
    intro j j' hjj e
    have h1 := hc j
    have h2 := hc j'
    rw [← e] at h2
    have hm : ((j : ℕ) + 1) * (k + 1) ≤ (j' : ℕ) * (k + 1) :=
      Nat.mul_le_mul_right _ (Fin.lt_def.1 hjj)
    have hm' : (j' : ℕ) * (k + 1) ≤ r * (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j'.2)
    have e1 : ((j : ℕ) + 1) * (k + 1) = (j : ℕ) * (k + 1) + k + 1 := by ring
    have e2 : (r + 1) * (k + 1) = r * (k + 1) + k + 1 := by ring
    have hT' := hT (g j) (g j).2 (c j) (c j')
    have := hTle (g j) (g j).2
    have h3 := hT' (by omega) (by omega)
    omega
  have ginj : Function.Injective g := by
    intro j j' e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j j' h e
    · exact key j' j h e.symm
  have := Fintype.card_le_of_injective g ginj
  simp at this

/-! ### the table -/

noncomputable def R : ℕ → ℕ → ℕ
  | r => row {v | ∃ i : Fin r, ∃ c, 0 < c ∧ (Finset.range c).sum (R i.1) = v}
decreasing_by exact i.2

def PR (r : ℕ) : Set ℕ := {v | ∃ i < r, ∃ c, 0 < c ∧ (Finset.range c).sum (R i) = v}

lemma R_eq (r : ℕ) : R r = row (PR r) := by
  rw [R]
  congr 1
  ext v
  simp only [PR, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, c, h⟩
    exact ⟨i.1, i.2, c, h⟩
  · rintro ⟨i, hi, c, h⟩
    exact ⟨⟨i, hi⟩, c, h⟩

lemma PR_roomy (r : ℕ) : Roomy (PR r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    apply roomy_of
    intro i hi
    rw [R_eq]
    exact row_inj (ih i hi)

lemma avail (r v : ℕ) : Available R r v ↔ v ∉ PR r := by
  unfold Available PR sumPrefix
  simp only [Set.mem_ofPred_eq, not_exists, not_and]

end GH399903

theorem OMA.solution : OMA.R_oeis_a399903_R1.H1 := by
  refine ⟨GH399903.R, fun r b => (GH399903.L (GH399903.PR r) b).length, fun r => rfl, ?_⟩
  intro r b
  exact GH399903.row_main (GH399903.PR_roomy r) GH399903.R r (GH399903.R_eq r)
    (GH399903.avail r) b

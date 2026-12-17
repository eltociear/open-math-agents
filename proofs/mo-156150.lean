import OMAStatements.S_mo_156150
import Mathlib

namespace OMA.P_mo_156150
open OMA.S_mo_156150

instance gMul (G : Grp) : Mul G.Carrier := ⟨G.mul⟩
instance gOne (G : Grp) : One G.Carrier := ⟨G.one⟩
instance gInv (G : Grp) : Inv G.Carrier := ⟨G.inv⟩

instance gGroup (G : Grp) : Group G.Carrier where
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

section
variable (G : Grp)
lemma mulE (a b : G.Carrier) : G.mul a b = a * b := rfl
lemma oneE : G.one = (1 : G.Carrier) := rfl
lemma invE (a : G.Carrier) : G.inv a = a⁻¹ := rfl
end

lemma eval_append (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (u v : Word m) :
    evalWord G ρ (u ++ v) = evalWord G ρ u * evalWord G ρ v := by
  induction u with
  | nil => simp [evalWord, oneE]
  | cons x u ih =>
    obtain ⟨i, b⟩ := x
    cases b <;> simp [evalWord, ih, mulE, mul_assoc]

lemma eval_invert (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (u : Word m) :
    evalWord G ρ (invertWord u) = (evalWord G ρ u)⁻¹ := by
  induction u with
  | nil => simp [evalWord, invertWord, oneE]
  | cons x u ih =>
    obtain ⟨i, b⟩ := x
    cases b <;> simp [evalWord, invertWord, eval_append, ih, mulE, invE, oneE, mul_inv_rev]

lemma eval_map (G : Grp) {m : Nat} (ρ : Fin (m + 1) → G.Carrier) (u : Word m) :
    evalWord G ρ (u.map (fun p => (p.1.castSucc, p.2))) =
      evalWord G (fun i => ρ i.castSucc) u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨i, b⟩ := x
    cases b <;> simp [evalWord, ih]

def Rel (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) : Prop :=
  evalWord G ρ b.conj * ρ b.src * (evalWord G ρ b.conj)⁻¹ = ρ b.dst

lemma rep_iff (P : RibbonPres) (G : Grp) (ρ : Fin (P.numDisks + 1) → G.Carrier) :
    IsRibbonRep P G ρ ↔ ∀ b ∈ P.bands, Rel G ρ b := Iff.rfl

lemma bij_of_iff (P : RibbonPres) (L : List (BandRel (P.numDisks + 1))) (G : Grp)
    (h : ∀ ρ, (∀ b ∈ P.bands, Rel G ρ b) ↔ (∀ b ∈ L, Rel G ρ b)) :
    RepBijection P ⟨P.numDisks, L⟩ G :=
  ⟨fun x => ⟨x.1, (h x.1).1 x.2⟩, fun y => ⟨y.1, (h y.1).2 y.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma bij_symm {P Q : RibbonPres} {G : Grp} (h : RepBijection P Q G) : RepBijection Q P G := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨g, f, h2, h1⟩

lemma bij_trans {P Q R : RibbonPres} {G : Grp} (h : RepBijection P Q G)
    (h' : RepBijection Q R G) : RepBijection P R G := by
  obtain ⟨f, g, h1, h2⟩ := h
  obtain ⟨f', g', h1', h2'⟩ := h'
  exact ⟨fun x => f' (f x), fun y => g (g' y), fun x => by simp [h1', h1],
    fun y => by simp [h2, h2']⟩

lemma bij_stab (P : RibbonPres) (a : Fin (P.numDisks + 1)) (w : Word (P.numDisks + 1))
    (G : Grp) : RepBijection P (stabilize P a w) G := by
  have key : ∀ ρ' : Fin (P.numDisks + 1 + 1) → G.Carrier, IsRibbonRep (stabilize P a w) G ρ' ↔
      (evalWord G (fun i => ρ' i.castSucc) w * ρ' a.castSucc *
        (evalWord G (fun i => ρ' i.castSucc) w)⁻¹ = ρ' (Fin.last _)) ∧
      IsRibbonRep P G (fun i => ρ' i.castSucc) := by
    intro ρ'
    constructor
    · intro h
      refine ⟨?_, fun b hb => ?_⟩
      · have := h _ List.mem_cons_self
        rw [← eval_map G ρ' w]; exact this
      · have := h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hb))
        rw [← eval_map G ρ' b.conj]; exact this
    · rintro ⟨h1, h2⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [← eval_map G ρ' w] at h1; exact h1
      · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        have := h2 b' hb'
        rw [← eval_map G ρ' b'.conj] at this; exact this
  refine ⟨fun x => ⟨(Fin.snoc (α := fun _ => G.Carrier) (n := P.numDisks + 1) x.1
      (evalWord G x.1 w * x.1 a * (evalWord G x.1 w)⁻¹) : Fin (P.numDisks + 1 + 1) → G.Carrier), ?_⟩,
    fun y => ⟨fun i => y.1 i.castSucc, ((key y.1).1 y.2).2⟩, ?_, ?_⟩
  · refine (key _).2 ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨by simp, x.2⟩
  · intro x; apply Subtype.ext; funext i; simp
  · intro y
    apply Subtype.ext
    have h1 := ((key y.1).1 y.2).1
    show (Fin.snoc (α := fun _ => G.Carrier) (n := P.numDisks + 1) (fun i => y.1 i.castSucc)
      (evalWord G (fun i => y.1 i.castSucc) w * y.1 a.castSucc *
        (evalWord G (fun i => y.1 i.castSucc) w)⁻¹) : Fin (P.numDisks + 1 + 1) → G.Carrier) = y.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact h1
    · simp only [Fin.snoc_castSucc]

lemma part1 (P Q : RibbonPres) (h : StableEquiv P Q) (G : Grp) : RepBijection P Q G := by
  induction h with
  | refl P => exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | symm _ ih => exact bij_symm ih
  | trans _ _ ih1 ih2 => exact bij_trans ih1 ih2
  | stab P a w => exact bij_stab P a w G
  | invBand P pre post b hb =>
    apply bij_of_iff
    intro ρ
    rw [hb]
    have : Rel G ρ (invertBand b) ↔ Rel G ρ b := by
      simp only [Rel, invertBand, eval_invert, inv_inv]
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    simp only [List.forall_mem_append, List.forall_mem_cons, this]
  | swapBands P pre post b₁ b₂ hb =>
    apply bij_of_iff
    intro ρ
    rw [hb]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    tauto
  | selfSlide P pre post b hb =>
    apply bij_of_iff
    intro ρ
    rw [hb]
    have : Rel G ρ { src := b.src, dst := b.dst, conj := b.conj ++ [(b.src, true)] } ↔
        Rel G ρ b := by
      simp only [Rel, eval_append, evalWord, mulE, oneE, mul_one]
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    simp only [List.forall_mem_append, List.forall_mem_cons, this]

def band1 : BandRel 2 := ⟨0, 1, []⟩
def band2 : BandRel 2 := ⟨0, 1, [(0, true), (1, true)]⟩
def P1 : RibbonPres := ⟨1, [band1]⟩
def P2 : RibbonPres := ⟨1, [band2]⟩

lemma conn (b : BandRel 2) (hs : b.src = 0) (hd : b.dst = 1) :
    IsConnectedRibbon ⟨1, [b]⟩ := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · exact BandReach.refl _
  · have := BandReach.step_fwd (P := ⟨1, [b]⟩) (b := b) (k := b.dst) (by simp)
      (BandReach.refl _)
    rw [hs, hd] at this
    exact this

lemma rep1 (G : Grp) (ρ : Fin 2 → G.Carrier) : IsRibbonRep P1 G ρ ↔ ρ 0 = ρ 1 := by
  constructor
  · intro h
    have := h band1 (List.mem_singleton_self _)
    simpa [band1, evalWord, mulE, oneE, invE] using this
  · intro h b hb
    obtain rfl := List.mem_singleton.mp hb
    simpa [band1, evalWord, mulE, oneE, invE] using h

lemma rep2 (G : Grp) (ρ : Fin 2 → G.Carrier) : IsRibbonRep P2 G ρ ↔
    ρ 0 * ρ 1 * ρ 0 * (ρ 0 * ρ 1)⁻¹ = ρ 1 := by
  constructor
  · intro h
    have := h band2 (List.mem_singleton_self _)
    simpa [band2, evalWord, mulE, oneE, invE] using this
  · intro h b hb
    obtain rfl := List.mem_singleton.mp hb
    simpa [band2, evalWord, mulE, oneE, invE] using h

abbrev S3 : Grp where
  Carrier := Equiv.Perm (Fin 3)
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_left_inv := inv_mul_cancel
  mul_right_inv := mul_inv_cancel

lemma abel_iff (G : Grp) (hc' : ∀ x y : G.Carrier, x * y = y * x) (x y : G.Carrier) :
    x = y ↔ x * y * x * (x * y)⁻¹ = y := by
  rw [hc' (x * y) x, mul_assoc, mul_inv_cancel, mul_one]

def s1 : S3.Carrier := (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
def s2 : S3.Carrier := (Equiv.swap 1 2 : Equiv.Perm (Fin 3))

end OMA.P_mo_156150

open OMA.S_mo_156150 OMA.P_mo_156150 in
/-- Each stable move preserves the representation predicate (stabilization extends ρ by the
forced new generator via Fin.snoc); connected presentations collapse in abelian groups by
induction on reachability; the unknot band vs. the trefoil braid band x0x1x0 = x1x0x1 agree on
abelian groups but S3 has strictly more braid-relation reps, contradicting a bijection. -/
theorem OMA.solution : type_of% @OMA.S_mo_156150.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro P hP G hc ρ hρ i
    have hc' : ∀ x y : G.Carrier, x * y = y * x := hc
    have hb : ∀ b ∈ P.bands, ρ b.src = ρ b.dst := by
      intro b hb
      have := hρ b hb
      simp only [mulE, invE] at this
      rw [← this, hc' (evalWord G ρ b.conj), mul_assoc, mul_inv_cancel, mul_one]
    have reach : ∀ a k, BandReach P a k → ρ a = ρ k := by
      intro a k h
      induction h with
      | refl i => rfl
      | step_fwd hm _ ih => rw [hb _ hm, ih]
      | step_bwd hm _ ih => rw [← hb _ hm, ih]
    exact (reach _ _ (hP.2 i)).symm
  · refine ⟨P1, P2, rfl, rfl, conn band1 rfl rfl, conn band2 rfl rfl, ?_, ?_⟩
    · intro G hc
      have hc' : ∀ x y : G.Carrier, x * y = y * x := hc
      apply bij_of_iff P1 [band2] G
      intro ρ
      refine (rep1 G ρ).trans (Iff.trans ?_ (rep2 G ρ).symm)
      exact abel_iff G hc' _ _
    · intro hse
      obtain ⟨_, bwd, _, h2⟩ := part1 P1 P2 hse S3
      have hs : s1 ≠ s2 := by decide
      have hbr : IsRibbonRep P2 S3 ![s1, s2] := by
        exact (rep2 S3 ![s1, s2]).2 (by decide)
      have hdiag : ∀ x : S3.Carrier, IsRibbonRep P2 S3 ![x, x] := by
        intro x; exact (rep2 S3 ![x, x]).2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; group)
      let F : Option S3.Carrier → {ρ // IsRibbonRep P2 S3 ρ} := fun o =>
        match o with
        | none => ⟨![s1, s2], hbr⟩
        | some x => ⟨![x, x], hdiag x⟩
      have hF : Function.Injective F := by
        intro o1 o2 h
        rcases o1 with _ | x <;> rcases o2 with _ | y
        · rfl
        · have h0 := congrArg (fun r => r.1 0) h
          have h1 := congrArg (fun r => r.1 1) h
          simp [F] at h0 h1
          exact absurd (h0.trans h1.symm) hs
        · have h0 := congrArg (fun r => r.1 0) h
          have h1 := congrArg (fun r => r.1 1) h
          simp [F] at h0 h1
          exact absurd (h0.symm.trans h1) hs
        · have h0 := congrArg (fun r => r.1 0) h
          simp [F] at h0
          rw [h0]
      have hbwd : Function.Injective bwd := by
        intro a b h; rw [← h2 a, ← h2 b, h]
      have hev : Function.Injective (fun r : {ρ // IsRibbonRep P1 S3 ρ} => r.1 0) := by
        intro a b h
        apply Subtype.ext
        funext i
        fin_cases i
        · exact h
        · have ha := (rep1 S3 a.1).1 a.2
          have hb := (rep1 S3 b.1).1 b.2
          show a.1 1 = b.1 1
          exact ha.symm.trans (h.trans hb)
      have := Fintype.card_le_of_injective _ (hev.comp (hbwd.comp hF))
      simp [Fintype.card_option] at this

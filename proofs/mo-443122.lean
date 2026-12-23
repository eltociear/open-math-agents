import OMAStatements.S_mo_443122
import Mathlib

namespace OMA.P_mo_443122
open OMA.S_mo_443122

theorem qext {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p q : QuadMap A B}
    (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p; cases q
  rw [QuadMap.mk.injEq]
  funext x; exact h x

section part1
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def toQ (φ : WhiteheadGamma A →+ B) : QuadMap A B where
  toFun x := φ (whiteheadMk x)
  map_neg' x := by
    have hm : FreeAbelianGroup.of (-x) - FreeAbelianGroup.of x ∈ whiteheadRel A :=
      AddSubgroup.subset_closure (Or.inl ⟨x, rfl⟩)
    have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of (-x) - FreeAbelianGroup.of x) :
        WhiteheadGamma A) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hm
    rw [QuotientAddGroup.mk_sub] at h0
    have := congrArg φ h0
    rw [map_sub, map_zero] at this
    exact sub_eq_zero.mp this
  cross_add_left' x y z := by
    have hm : FreeAbelianGroup.of (x + y + z) - FreeAbelianGroup.of (x + y) -
           FreeAbelianGroup.of (x + z) - FreeAbelianGroup.of (y + z) +
           FreeAbelianGroup.of x + FreeAbelianGroup.of y + FreeAbelianGroup.of z ∈ whiteheadRel A :=
      AddSubgroup.subset_closure (Or.inr ⟨x, y, z, rfl⟩)
    have h0 := (QuotientAddGroup.eq_zero_iff _).2 hm
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add] at h0
    have := congrArg φ h0
    simp only [map_sub, map_add, map_zero] at this
    simp only [whiteheadMk]
    linear_combination (norm := abel) this

def fromQ (q : QuadMap A B) : WhiteheadGamma A →+ B :=
  QuotientAddGroup.lift (whiteheadRel A) (FreeAbelianGroup.lift q.toFun) (by
    rw [whiteheadRel, AddSubgroup.closure_le]
    rintro g (⟨x, rfl⟩ | ⟨x, y, z, rfl⟩)
    · simp [AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of, q.map_neg']
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add,
        FreeAbelianGroup.lift_apply_of]
      have := q.cross_add_left' x y z
      linear_combination (norm := abel) this)

def part1Equiv : (WhiteheadGamma A →+ B) ≃+ QuadMap A B where
  toFun := toQ
  invFun := fromQ
  left_inv φ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro x
    simp [fromQ, toQ, whiteheadMk, FreeAbelianGroup.lift_apply_of]
  right_inv q := by
    apply qext; intro x
    simp [fromQ, toQ, whiteheadMk, FreeAbelianGroup.lift_apply_of]
  map_add' φ ψ := by
    apply qext; intro x; rfl

end part1

section part2
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (z : AbelianThreeCocycle A B)

theorem tr_id (x y : A) :
    z.c (x + y) (x + y) - z.c x x - z.c y y = z.c x y + z.c y x := by
  have h1 := z.hex₁ x y (x + y)
  have h2 := z.hex₂ x x y
  have h3 := z.hex₂ y x y
  have h4 := z.cocycle x y x y
  rw [add_comm y x] at h4
  linear_combination (norm := abel) h1 - h2 - h3 + h4

theorem b_add (x y w : A) :
    (z.c (x + y) w + z.c w (x + y)) = (z.c x w + z.c w x) + (z.c y w + z.c w y) := by
  have h1 := z.hex₁ x y w
  have h2 := z.hex₂ w x y
  linear_combination (norm := abel) h1 - h2

theorem b_zero (w : A) : z.c 0 w + z.c w 0 = 0 := by
  have := b_add z 0 0 w
  rw [add_zero] at this
  have h2 : z.c 0 w + z.c w 0 - (z.c 0 w + z.c w 0) =
      (z.c 0 w + z.c w 0) + (z.c 0 w + z.c w 0) - (z.c 0 w + z.c w 0) := by rw [← this]
  rw [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

theorem q_zero : z.c 0 0 = 0 := by
  have h := tr_id z 0 0
  have hb := b_zero z 0
  rw [add_zero] at h
  linear_combination (norm := abel) -h - hb

theorem q_neg (x : A) : z.c (-x) (-x) = z.c x x := by
  have h := tr_id z x (-x)
  rw [add_neg_cancel, q_zero] at h
  have hb := b_add z (-x) x x
  rw [neg_add_cancel, b_zero] at hb
  linear_combination (norm := abel) -h + hb

def trace0 : AbelianThreeCocycle A B →+ QuadMap A B where
  toFun z :=
    { toFun := fun x => z.c x x
      map_neg' := q_neg z
      cross_add_left' := fun x y w => by
        have e1 := tr_id z (x + y) w
        have e2 := tr_id z x w
        have e3 := tr_id z y w
        have e4 := b_add z x y w
        linear_combination (norm := abel) e1 - e2 - e3 + e4 }
  map_zero' := by apply qext; intro x; rfl
  map_add' u v := by apply qext; intro x; rfl

def tr : AbelianH3 A B →+ QuadMap A B :=
  QuotientAddGroup.lift (AbelianThreeCoboundary A B) trace0 (by
    rintro _ ⟨f, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply qext; intro x
    show (coboundary f).c x x = 0
    simp [coboundary])

end part2

section part3
variable {I B : Type*} [AddCommGroup B] (q : QuadMap (FreeAbelianGroup I) B)

def bq (x y : FreeAbelianGroup I) : B := q.toFun (x + y) - q.toFun x - q.toFun y

theorem bq_add (x y w : FreeAbelianGroup I) : bq q (x + y) w = bq q x w + bq q y w := by
  have := q.cross_add_left' x y w
  simp only [bq]; linear_combination (norm := abel) this

theorem bq_symm (x y : FreeAbelianGroup I) : bq q x y = bq q y x := by
  simp only [bq]; rw [add_comm x y]; abel

theorem q0 : q.toFun 0 = 0 := by
  have := q.cross_add_left' 0 0 0
  simp only [add_zero] at this
  have h2 : q.toFun 0 - q.toFun 0 - q.toFun 0 - (q.toFun 0 - q.toFun 0 - q.toFun 0) =
      (q.toFun 0 - q.toFun 0 - q.toFun 0) + (q.toFun 0 - q.toFun 0 - q.toFun 0) -
      (q.toFun 0 - q.toFun 0 - q.toFun 0) := by rw [← this]
  rw [sub_self, add_sub_cancel_right] at h2
  linear_combination (norm := abel) h2

theorem bq_self (x : FreeAbelianGroup I) : bq q x x = q.toFun x + q.toFun x := by
  have h := bq_add q (-x) x x
  rw [neg_add_cancel] at h
  have hn := q.map_neg' x
  simp only [bq, neg_add_cancel, q0, zero_add] at h ⊢
  linear_combination (norm := abel) -h + hn

/-- An asymmetric splitting matrix of the bilinear form along a well-order of `I`. -/
noncomputable def Mx (i j : I) : B :=
  letI := Classical.propDecidable
  if i = j then q.toFun (FreeAbelianGroup.of i)
  else if WellOrderingRel i j then bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) else 0

noncomputable def cL : FreeAbelianGroup I →+ (FreeAbelianGroup I →+ B) :=
  FreeAbelianGroup.lift (fun i => FreeAbelianGroup.lift (fun j => Mx q i j))

theorem M_split (i j : I) :
    Mx q i j + Mx q j i = bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) := by
  unfold Mx
  by_cases hij : i = j
  · subst hij; simp only [if_true]; rw [bq_self]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, if_false]
    rcases trichotomous_of WellOrderingRel i j with h | h | h
    · have h' : ¬ WellOrderingRel j i := fun h2 => asymm h h2
      simp [h, h']
    · exact absurd h hij
    · have h' : ¬ WellOrderingRel i j := fun h2 => asymm h h2
      simp [h, h', bq_symm q (FreeAbelianGroup.of j)]

theorem c_split (x y : FreeAbelianGroup I) : cL q x y + cL q y x = bq q x y := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp [bq, q0]
  | of i =>
    induction y using FreeAbelianGroup.induction_on with
    | zero => simp [bq, q0]
    | of j => simp [cL, FreeAbelianGroup.lift_apply_of, M_split]
    | neg j hj =>
      have h := bq_add q (-FreeAbelianGroup.of j) (FreeAbelianGroup.of j) (FreeAbelianGroup.of i)
      rw [neg_add_cancel] at h
      have h0 : bq q 0 (FreeAbelianGroup.of i) = 0 := by simp [bq, q0]
      rw [h0, bq_symm q (-FreeAbelianGroup.of j), bq_symm q (FreeAbelianGroup.of j)] at h
      simp only [map_neg, AddMonoidHom.neg_apply]
      linear_combination (norm := abel) -hj + h
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, AddMonoidHom.add_apply]
      rw [bq_symm q _ (y₁ + y₂), bq_add, bq_symm q y₁, bq_symm q y₂]
      linear_combination (norm := abel) h₁ + h₂
  | neg i hi =>
    have h := bq_add q (-FreeAbelianGroup.of i) (FreeAbelianGroup.of i) y
    rw [neg_add_cancel] at h
    have h0 : bq q 0 y = 0 := by simp [bq, q0]
    rw [h0] at h
    simp only [map_neg, AddMonoidHom.neg_apply]
    linear_combination (norm := abel) -hi + h
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [bq_add]
    linear_combination (norm := abel) h₁ + h₂

theorem c_diag (x : FreeAbelianGroup I) : cL q x x = q.toFun x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp [q0]
  | of i => simp [cL, FreeAbelianGroup.lift_apply_of, Mx]
  | neg i hi =>
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
    rw [q.map_neg']; exact hi
  | add x y hx hy =>
    have hs := c_split q x y
    simp only [map_add, AddMonoidHom.add_apply]
    simp only [bq] at hs
    linear_combination (norm := abel) hx + hy + hs

noncomputable def cocyc : AbelianThreeCocycle (FreeAbelianGroup I) B where
  h := fun _ _ _ => 0
  c := fun x y => cL q x y
  cocycle := fun _ _ _ _ => by simp
  hex₁ := fun x y w => by simp
  hex₂ := fun x y w => by simp

end part3

end OMA.P_mo_443122

open OMA.P_mo_443122 OMA.S_mo_443122 in
/-- Whitehead's Γ is universal for quadratic maps by construction; for an abelian 3-cocycle the
hexagon and cocycle identities make `c(x,y)+c(y,x)` biadditive and `x ↦ c(x,x)` its quadratic
refinement; on a free abelian group a triangular splitting of the polar form gives a bilinear `c`. -/
theorem OMA.solution : type_of% @OMA.S_mo_443122.main := by
  refine ⟨fun A B _ _ => ⟨part1Equiv, fun φ x => rfl⟩, fun A B _ _ => ⟨tr, fun z x => rfl,
    fun z x y => tr_id z x y⟩, fun I B _ q => ⟨cocyc q, fun x => c_diag q x⟩⟩

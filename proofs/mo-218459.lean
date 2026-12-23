import OMAStatements.S_mo_218459
import Mathlib

/-! Diagram chase for the induction step, induction on the filtration level, and a concrete model. -/

namespace OMA.P_mo_218459

open OMA.S_mo_218459

section grp
variable {G : Type} (A : AbGroup G)

theorem g_add_zero (x : G) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]

theorem g_add_right_neg (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem g_left_cancel {x y z : G} (h : A.add x y = A.add x z) : y = z := by
  have h2 := congrArg (A.add (A.neg x)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2

theorem g_right_cancel {x y z : G} (h : A.add y x = A.add z x) : y = z := by
  rw [A.add_comm y x, A.add_comm z x] at h
  exact g_left_cancel A h

theorem g_sub_add_cancel (x y : G) : A.add (A.sub x y) y = x := by
  unfold AbGroup.sub
  rw [A.add_assoc, A.add_left_neg, g_add_zero]

theorem g_sub_self (x : G) : A.sub x x = A.zero := g_add_right_neg A x

theorem g_eq_of_sub_eq_zero {x y : G} (h : A.sub x y = A.zero) : x = y := by
  have h2 := g_sub_add_cancel A x y
  rw [h, A.zero_add] at h2
  exact h2.symm

theorem g_sub_sub_self (y d : G) : A.sub y (A.sub y d) = d := by
  apply g_right_cancel A (x := A.sub y d)
  rw [g_sub_add_cancel, A.add_comm, g_sub_add_cancel]

end grp

section hom
variable {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B)

theorem h_map_zero : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [g_add_zero]; exact h.symm
  exact g_left_cancel B h2

theorem h_map_neg (x : G) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply g_right_cancel B (x := f.toFun x)
  rw [← f.map_add, A.add_left_neg, B.add_left_neg, h_map_zero]

theorem h_map_sub (x y : G) : f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  unfold AbGroup.sub
  rw [f.map_add, h_map_neg]

theorem h_inj_of_ker (h : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  apply g_eq_of_sub_eq_zero A
  apply h
  rw [h_map_sub, hxy, g_sub_self]

theorem h_ker_of_inj (h : ∀ x y, f.toFun x = f.toFun y → x = y) :
    ∀ x, f.toFun x = B.zero → x = A.zero := by
  intro x hx
  apply h
  rw [hx, h_map_zero]

end hom

section diag
variable {A't At A''t B't Bt B''t Ct : Type}
  {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
  {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}
  (Δ : InductionDiagram A' A A'' B' B B'' C)

theorem lift (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) (y : Bt) :
    ∃ y' : B't, ∃ x : At, Δ.bot.incl.toFun y' = B.sub y (Δ.dCurr.toFun x) := by
  obtain ⟨w, hw⟩ := hs (Δ.bot.proj.toFun y)
  obtain ⟨x, hx⟩ := Δ.top.proj_surj w
  have h0 : Δ.bot.proj.toFun (B.sub y (Δ.dCurr.toFun x)) = B''.zero := by
    rw [h_map_sub, Δ.comm_right, hx, hw, g_sub_self]
  obtain ⟨y', hy'⟩ := (Δ.bot.exact_mid _).1 h0
  exact ⟨y', x, hy'⟩

theorem p1a (hE : ExactAt Δ.dPrev Δ.normPrev)
    (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) : ExactAt Δ.dCurr Δ.norm := by
  intro y
  constructor
  · intro hy
    obtain ⟨y', x, hy'⟩ := lift Δ hs y
    have hN : Δ.normPrev.toFun y' = C.zero := by
      show Δ.norm.toFun (Δ.bot.incl.toFun y') = C.zero
      rw [hy', h_map_sub, hy, Δ.weil_recip, g_sub_self]
    obtain ⟨x', hx'⟩ := (hE y').1 hN
    refine ⟨A.add (Δ.top.incl.toFun x') x, ?_⟩
    rw [Δ.dCurr.map_add, Δ.comm_left, hx', hy', g_sub_add_cancel]
  · rintro ⟨x, rfl⟩
    exact Δ.weil_recip x

theorem p1b (hP : ∀ x y : A't, Δ.dPrev.toFun x = Δ.dPrev.toFun y → x = y)
    (hG : ∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) :
    ∀ x y : At, Δ.dCurr.toFun x = Δ.dCurr.toFun y → x = y := by
  apply h_inj_of_ker
  intro z hz
  have h1 : Δ.dGrad.toFun (Δ.top.proj.toFun z) = B''.zero := by
    rw [← Δ.comm_right, hz, h_map_zero]
  have h2 := h_ker_of_inj Δ.dGrad hG _ h1
  obtain ⟨x', hx'⟩ := (Δ.top.exact_mid _).1 h2
  have h3 : Δ.bot.incl.toFun (Δ.dPrev.toFun x') = B.zero := by
    rw [← Δ.comm_left, hx', hz]
  have h4 := h_ker_of_inj Δ.bot.incl Δ.bot.incl_inj _ h3
  have h5 := h_ker_of_inj Δ.dPrev hP _ h4
  rw [← hx', h5, h_map_zero]

theorem p1c (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) (y : Bt) :
    ∃ y' : B't, ∃ x : At, B.sub y (Δ.bot.incl.toFun y') = Δ.dCurr.toFun x := by
  obtain ⟨y', x, hy'⟩ := lift Δ hs y
  refine ⟨y', x, ?_⟩
  rw [hy', g_sub_sub_self]

theorem p1d (hG : ∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) (y' : B't) :
    (∃ x : At, Δ.dCurr.toFun x = Δ.bot.incl.toFun y') ↔
      (∃ x' : A't, Δ.dPrev.toFun x' = y') := by
  constructor
  · rintro ⟨x, hx⟩
    have h0 : Δ.bot.proj.toFun (Δ.bot.incl.toFun y') = B''.zero :=
      (Δ.bot.exact_mid _).2 ⟨y', rfl⟩
    have h1 : Δ.dGrad.toFun (Δ.top.proj.toFun x) = B''.zero := by
      rw [← Δ.comm_right, hx, h0]
    have h2 := h_ker_of_inj Δ.dGrad hG _ h1
    obtain ⟨x', hx'⟩ := (Δ.top.exact_mid _).1 h2
    refine ⟨x', Δ.bot.incl_inj _ _ ?_⟩
    rw [← Δ.comm_left, hx', hx]
  · rintro ⟨x', rfl⟩
    exact ⟨Δ.top.incl.toFun x', Δ.comm_left x'⟩

end diag

section filt
variable {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
  (Φ : MerkurjevFiltration M D F)

theorem p2a (n : Nat) : ∀ x : Mt, (Φ.Mfilt n).mem x →
    (Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) := by
  induction n with
  | zero => exact fun x hx => ⟨fun _ => hx, Φ.boundary_zero_M0 x⟩
  | succ n ih =>
    intro x hx
    refine ⟨fun h => ?_, Φ.boundary_zero_M0 x⟩
    have h1 : (Φ.Dfilt n).mem (Φ.boundary.toFun x) := by
      rw [h]; exact (Φ.Dfilt n).zero_mem
    exact (ih x (Φ.prop46_4_inj n x hx h1)).1 h

theorem p2b (n : Nat) : ∀ y : Dt, (Φ.Dfilt n).mem y →
    (Φ.norm.toFun y = F.zero ↔ ∃ x : Mt, (Φ.Mfilt n).mem x ∧ Φ.boundary.toFun x = y) := by
  induction n with
  | zero =>
    intro y hy
    constructor
    · intro h
      refine ⟨M.zero, (Φ.Mfilt 0).zero_mem, ?_⟩
      rw [Φ.D0_exact y hy h, h_map_zero]
    · rintro ⟨x, -, rfl⟩
      exact Φ.weil_recip x
  | succ n ih =>
    intro y hy
    constructor
    · intro h
      obtain ⟨x, hx, hd⟩ := Φ.prop46_4_surj n y hy
      have hN : Φ.norm.toFun (D.sub y (Φ.boundary.toFun x)) = F.zero := by
        rw [h_map_sub, h, Φ.weil_recip, g_sub_self]
      obtain ⟨x', hx', e⟩ := (ih _ hd).1 hN
      refine ⟨M.add x' x, (Φ.Mfilt (n + 1)).add_mem (Φ.M_mono n x' hx') hx, ?_⟩
      rw [Φ.boundary.map_add, e, g_sub_add_cancel]
    · rintro ⟨x, -, rfl⟩
      exact Φ.weil_recip x

theorem p3 (hM : ∀ x : Mt, ∃ n : Nat, (Φ.Mfilt n).mem x)
    (hD : ∀ y : Dt, ∃ n : Nat, (Φ.Dfilt n).mem y) :
    (∀ x : Mt, Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) ∧
      ExactAt Φ.boundary Φ.norm := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := hM x
    exact p2a Φ n x hn
  · obtain ⟨n, hn⟩ := hD y
    constructor
    · intro h
      obtain ⟨x, -, e⟩ := (p2b Φ n y hn).1 h
      exact ⟨x, e⟩
    · rintro ⟨x, rfl⟩
      exact Φ.weil_recip x

end filt

/-- The additive group `ℤ × (ℕ → ℤ)`. -/
def gM : AbGroup (Int × (Nat → Int)) where
  zero := 0
  add x y := x + y
  neg x := -x
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm

/-- The additive group `ℤ`. -/
def gF : AbGroup Int where
  zero := 0
  add x y := x + y
  neg x := -x
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm

/-- Concrete model: zero boundary, norm the first projection, `D_n = ℤ × 0`. -/
def gΦ : MerkurjevFiltration gM gM gF where
  Mfilt _ := ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
  Dfilt _ :=
    { mem := fun y => y.2 = 0
      zero_mem := rfl
      add_mem := by
        intro x y hx hy
        show (x + y).2 = 0
        rw [Prod.snd_add, hx, hy, add_zero]
      neg_mem := by
        intro x hx
        show (-x).2 = 0
        rw [Prod.snd_neg, hx, neg_zero] }
  M_mono _ _ h := h
  D_mono _ _ h := h
  boundary := ⟨fun _ => 0, fun _ _ => (add_zero (0 : Int × (Nat → Int))).symm⟩
  norm := ⟨fun y => y.1, fun _ _ => rfl⟩
  boundary_preserves _ _ _ := rfl
  boundary_zero_M0 _ _ := rfl
  weil_recip _ := rfl
  D0_exact y h2 h1 := Prod.ext h1 h2
  prop46_4_inj _ _ _ _ := trivial
  prop46_4_surj n y hy := by
    refine ⟨0, trivial, ?_⟩
    show (y + -(0 : Int × (Nat → Int))).2 = 0
    rw [neg_zero, add_zero]
    exact hy

theorem p4 : ∃ (M : AbGroup (Int × (Nat → Int))) (D : AbGroup (Int × (Nat → Int)))
    (F : AbGroup Int) (Φ : MerkurjevFiltration M D F),
    (∃ y : Int × (Nat → Int), Φ.norm.toFun y ≠ F.zero) ∧
    (∃ x : Int × (Nat → Int), (Φ.Mfilt 0).mem x ∧ x ≠ M.zero) := by
  refine ⟨gM, gM, gF, gΦ, ⟨(1, 0), ?_⟩, ⟨(1, 0), trivial, ?_⟩⟩
  · show (1 : Int) ≠ 0
    exact one_ne_zero
  · intro h
    have h1 : (1 : Int) = 0 := congrArg Prod.fst h
    exact one_ne_zero h1

end OMA.P_mo_218459

/-- Diagram chases on the induction diagram, induction over the filtration level using
Prop. 46.4 and Weil reciprocity, exhaustion for the limit, and an explicit model on `ℤ × (ℕ → ℤ)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_218459.main :=
  ⟨fun Δ => ⟨OMA.P_mo_218459.p1a Δ, OMA.P_mo_218459.p1b Δ, OMA.P_mo_218459.p1c Δ,
      OMA.P_mo_218459.p1d Δ⟩,
    fun Φ n => ⟨OMA.P_mo_218459.p2a Φ n, OMA.P_mo_218459.p2b Φ n⟩,
    fun Φ => OMA.P_mo_218459.p3 Φ,
    OMA.P_mo_218459.p4⟩

import OMAStatements.S_mo_451749
import Mathlib

namespace OMA.P_mo_451749
open OMA.S_mo_451749

lemma line_dist : ∀ {u w : ℤ} (p : lineGraph.Walk u w), |w - u| ≤ (p.length : ℤ) := by
  intro u w p
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h' : u + 1 = v ∨ v + 1 = u := h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at ih ⊢
    constructor <;> omega

lemma pend_dist : ∀ {s w : Option ℤ} (p : pendantLine.Walk s w) (u : ℤ), s = some u →
    (p.length : ℤ) < u → ∃ x : ℤ, w = some x ∧ |x - u| ≤ (p.length : ℤ) := by
  intro s w p
  induction p with
  | nil =>
    intro u hs _
    exact ⟨u, hs, by simp⟩
  | @cons s v w h p ih =>
    intro u hs hlen
    rw [SimpleGraph.Walk.length_cons] at hlen ⊢
    push_cast at hlen ⊢
    subst hs
    have h' : (∃ a b : ℤ, some u = some a ∧ v = some b ∧ (a + 1 = b ∨ b + 1 = a)) ∨
        (some u = none ∧ v = some 0) ∨ (some u = some 0 ∧ v = none) := h
    rcases h' with ⟨a, b, ha, hv, hab⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · have hua : u = a := Option.some.inj ha
      obtain ⟨x, hx, hxb⟩ := ih b hv (by omega)
      refine ⟨x, hx, ?_⟩
      rw [abs_le] at hxb ⊢
      constructor <;> omega
    · cases h1
    · have hu0 : u = 0 := Option.some.inj h1
      omega

lemma line_walk : ∀ (n : ℕ) (u x : ℤ), |x - u| ≤ (n : ℤ) →
    ∃ p : lineGraph.Walk u x, p.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro u x h
    rw [abs_le] at h
    push_cast at h
    have hxu : u = x := by omega
    subst hxu
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩
  | succ n ih =>
    intro u x h
    rw [abs_le] at h
    push_cast at h
    rcases lt_trichotomy x u with hlt | heq | hgt
    · obtain ⟨p, hp⟩ := ih (u - 1) x (by rw [abs_le]; constructor <;> omega)
      have hadj : lineGraph.Adj u (u - 1) := Or.inr (by omega)
      exact ⟨SimpleGraph.Walk.cons hadj p, by rw [SimpleGraph.Walk.length_cons]; omega⟩
    · subst heq
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih (u + 1) x (by rw [abs_le]; constructor <;> omega)
      have hadj : lineGraph.Adj u (u + 1) := Or.inl rfl
      exact ⟨SimpleGraph.Walk.cons hadj p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

def shiftHom (c : ℤ) : lineGraph →g pendantLine where
  toFun x := some (x + c)
  map_rel' := by
    intro a b h
    have h' : a + 1 = b ∨ b + 1 = a := h
    exact Or.inl ⟨a + c, b + c, rfl, rfl, by omega⟩

lemma shiftHom_apply (c x : ℤ) : shiftHom c x = some (x + c) := rfl

lemma part3 (r : ℕ) : RootedBallIso pendantLine (some ((r : ℤ) + 1)) lineGraph 0 r := by
  have hg1 : ∀ x : ball lineGraph (0 : ℤ) r,
      (some (x.1 + ((r : ℤ) + 1)) : Option ℤ) ∈ ball pendantLine (some ((r : ℤ) + 1)) r := by
    intro x
    obtain ⟨p, hp⟩ := x.2
    refine ⟨(p.map (shiftHom ((r : ℤ) + 1))).copy
      (by rw [shiftHom_apply, zero_add]) (shiftHom_apply _ _), ?_⟩
    exact (SimpleGraph.Walk.length_copy _ _ _).trans_le
      ((SimpleGraph.Walk.length_map _ _).trans_le hp)
  obtain ⟨g, hgdef⟩ : ∃ g : ball lineGraph (0 : ℤ) r → ball pendantLine (some ((r : ℤ) + 1)) r,
      ∀ x, (g x).1 = some (x.1 + ((r : ℤ) + 1)) :=
    ⟨fun x => ⟨some (x.1 + ((r : ℤ) + 1)), hg1 x⟩, fun _ => rfl⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    rw [hgdef, hgdef] at h
    have h2 : x.1 + ((r : ℤ) + 1) = y.1 + ((r : ℤ) + 1) := Option.some.inj h
    exact Subtype.ext (by omega)
  have hgsurj : Function.Surjective g := by
    rintro ⟨w, p, hp⟩
    obtain ⟨x, hx, hxb⟩ := pend_dist p ((r : ℤ) + 1) rfl (by omega)
    have hx2 : |x - ((r : ℤ) + 1) - 0| ≤ (r : ℤ) := by
      rw [sub_zero]
      exact hxb.trans (by exact_mod_cast hp)
    obtain ⟨q, hq⟩ := line_walk r 0 (x - ((r : ℤ) + 1)) hx2
    refine ⟨⟨x - ((r : ℤ) + 1), q, hq⟩, Subtype.ext ?_⟩
    rw [hgdef]
    show some (x - ((r : ℤ) + 1) + ((r : ℤ) + 1)) = w
    rw [hx, sub_add_cancel]
  refine ⟨(Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm, ?_, ?_⟩
  · have h0 : (0 : ℤ) ∈ ball lineGraph (0 : ℤ) r := ⟨SimpleGraph.Walk.nil, Nat.zero_le r⟩
    have e1 : (Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm
        ⟨some ((r : ℤ) + 1), ⟨SimpleGraph.Walk.nil, Nat.zero_le r⟩⟩ = ⟨0, h0⟩ := by
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      show some ((r : ℤ) + 1) = (g ⟨0, h0⟩).1
      rw [hgdef, zero_add]
    rw [e1]
  · intro x y
    have hx : g ((Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm x) = x :=
      (Equiv.ofBijective g ⟨hginj, hgsurj⟩).apply_symm_apply x
    have hy : g ((Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm y) = y :=
      (Equiv.ofBijective g ⟨hginj, hgsurj⟩).apply_symm_apply y
    have key : ∀ a b : ball lineGraph (0 : ℤ) r,
        pendantLine.Adj (g a).1 (g b).1 ↔ lineGraph.Adj a.1 b.1 := by
      intro a b
      rw [hgdef, hgdef]
      constructor
      · intro h
        have h' : (∃ a' b' : ℤ, some (a.1 + ((r : ℤ) + 1)) = some a' ∧
            some (b.1 + ((r : ℤ) + 1)) = some b' ∧ (a' + 1 = b' ∨ b' + 1 = a')) ∨
            (some (a.1 + ((r : ℤ) + 1)) = none ∧ some (b.1 + ((r : ℤ) + 1)) = some 0) ∨
            (some (a.1 + ((r : ℤ) + 1)) = some 0 ∧ some (b.1 + ((r : ℤ) + 1)) = none) := h
        rcases h' with ⟨a', b', h1, h2, h3⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
        · have i1 := Option.some.inj h1
          have i2 := Option.some.inj h2
          show a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
          omega
        · cases h1
        · cases h1
      · intro h
        have h' : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := h
        exact Or.inl ⟨_, _, rfl, rfl, by omega⟩
    rw [← key, hx, hy]

lemma part4 (v : ℤ) : ¬ RootedBallIso pendantLine (some 0) lineGraph v 1 := by
  rintro ⟨e, -, -⟩
  have m0 : (some 0 : Option ℤ) ∈ ball pendantLine (some 0) 1 :=
    ⟨SimpleGraph.Walk.nil, Nat.zero_le 1⟩
  have a1 : pendantLine.Adj (some 0) (some 1) := Or.inl ⟨0, 1, rfl, rfl, Or.inl (by norm_num)⟩
  have a2 : pendantLine.Adj (some 0) (some (-1)) :=
    Or.inl ⟨0, -1, rfl, rfl, Or.inr (by norm_num)⟩
  have a3 : pendantLine.Adj (some 0) none := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have m1 : (some 1 : Option ℤ) ∈ ball pendantLine (some 0) 1 :=
    ⟨a1.toWalk, le_of_eq a1.length_toWalk⟩
  have m2 : (some (-1) : Option ℤ) ∈ ball pendantLine (some 0) 1 :=
    ⟨a2.toWalk, le_of_eq a2.length_toWalk⟩
  have m3 : (none : Option ℤ) ∈ ball pendantLine (some 0) 1 :=
    ⟨a3.toWalk, le_of_eq a3.length_toWalk⟩
  have bound : ∀ y : ball lineGraph v 1, |y.1 - v| ≤ 1 := by
    rintro ⟨y, p, hp⟩
    exact (line_dist p).trans (by exact_mod_cast hp)
  have dist : ∀ (x y : ball pendantLine (some 0) 1), x.1 ≠ y.1 → (e x).1 ≠ (e y).1 := by
    intro x y hne h
    exact hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  have b0 := bound (e ⟨_, m0⟩)
  have b1 := bound (e ⟨_, m1⟩)
  have b2 := bound (e ⟨_, m2⟩)
  have b3 := bound (e ⟨_, m3⟩)
  have d01 := dist ⟨_, m0⟩ ⟨_, m1⟩ (by simp)
  have d02 := dist ⟨_, m0⟩ ⟨_, m2⟩ (by simp)
  have d03 := dist ⟨_, m0⟩ ⟨_, m3⟩ (by simp)
  have d12 := dist ⟨_, m1⟩ ⟨_, m2⟩ (by simp)
  have d13 := dist ⟨_, m1⟩ ⟨_, m3⟩ (by simp)
  have d23 := dist ⟨_, m2⟩ ⟨_, m3⟩ (by simp)
  rw [abs_le] at b0 b1 b2 b3
  omega

end OMA.P_mo_451749

open OMA.S_mo_451749 OMA.P_mo_451749 in
/-- Every vertex is reachable from some 0 and has at most three neighbours; the ball around some (r+1) is the shifted line ball since short walks cannot reach the pendant vertex; and the four vertices of the 1-ball at some 0 cannot inject into a three-point line ball. -/
theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  refine ⟨?_, ?_, fun r => ⟨some ((r : ℤ) + 1), part3 r⟩, part4⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨some 0, ?_⟩
    have h0 : ∀ a : ℤ, pendantLine.Reachable (some 0) (some a) := by
      intro a
      refine Int.induction_on a ?_ (fun i ih => ?_) (fun i ih => ?_)
      · exact SimpleGraph.Reachable.refl _
      · exact ih.trans (SimpleGraph.Adj.reachable
          (Or.inl ⟨(i : ℤ), (i : ℤ) + 1, rfl, rfl, Or.inl rfl⟩))
      · exact ih.trans (SimpleGraph.Adj.reachable
          (Or.inl ⟨-(i : ℤ), -(i : ℤ) - 1, rfl, rfl, Or.inr (by ring)⟩))
    intro w
    cases w with
    | none => exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | some a => exact h0 a
  · intro v
    cases v with
    | none =>
      apply Set.Finite.subset (Set.finite_singleton (some (0 : ℤ)))
      intro w hw
      have h' : (∃ a b : ℤ, (none : Option ℤ) = some a ∧ w = some b ∧ (a + 1 = b ∨ b + 1 = a)) ∨
          ((none : Option ℤ) = none ∧ w = some 0) ∨ ((none : Option ℤ) = some 0 ∧ w = none) := hw
      rcases h' with ⟨a, b, h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h1
      · exact h2
      · cases h1
    | some a =>
      apply Set.Finite.subset
        (Set.toFinite ({some (a + 1), some (a - 1), none} : Set (Option ℤ)))
      intro w hw
      have h' : (∃ a' b : ℤ, some a = some a' ∧ w = some b ∧ (a' + 1 = b ∨ b + 1 = a')) ∨
          (some a = none ∧ w = some 0) ∨ (some a = some 0 ∧ w = none) := hw
      rcases h' with ⟨a', b, h1, h2, h3⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · have ha : a = a' := Option.some.inj h1
        have hb : b = a + 1 ∨ b = a - 1 := by omega
        rcases hb with hb | hb
        · rw [h2, hb]
          simp
        · rw [h2, hb]
          simp
      · cases h1
      · rw [h2]
        simp

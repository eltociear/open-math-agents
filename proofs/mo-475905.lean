import OMAStatements.S_mo_475905
open OMA.S_mo_475905

namespace OMA.P_mo_475905

variable {T : Opens} (A : Sections T)

theorem zg_res {u v : T.U} {s : A.M u} {x : T.X} (hz : ZeroGerm A u s x)
    (h : Sub T v u) (hx : T.mem v x) : ZeroGerm A v (A.res h s) x := by
  obtain ⟨w, hw, hxw, hz⟩ := hz
  have hmv : Sub T (T.meet w v) v := fun y hy => ((T.mem_meet w v y).1 hy).2
  have hmw : Sub T (T.meet w v) w := fun y hy => ((T.mem_meet w v y).1 hy).1
  have l : Sub T (T.meet w v) u := fun y hy => hw y (hmw y hy)
  refine ⟨T.meet w v, hmv, (T.mem_meet w v x).2 ⟨hxw, hx⟩, ?_⟩
  rw [A.trans h hmv l s, ← A.trans hw hmw l s, hz, A.res_zero]

theorem zg_of_res {u v : T.U} {s : A.M u} {x : T.X} (h : Sub T v u)
    (hz : ZeroGerm A v (A.res h s) x) : ZeroGerm A u s x := by
  obtain ⟨w, hw, hx, hz⟩ := hz
  have l : Sub T w u := fun y hy => h y (hw y hy)
  exact ⟨w, l, hx, by rw [← A.trans h hw l s]; exact hz⟩

theorem zg_zero {u : T.U} {x : T.X} (hx : T.mem u x) : ZeroGerm A u (A.zero u) x :=
  ⟨u, fun _ h => h, hx, A.res_zero _⟩

theorem zg_sub {u : T.U} {s t : A.M u} {x : T.X} (hs : ZeroGerm A u s x)
    (ht : ZeroGerm A u t x) : ZeroGerm A u (A.sub u s t) x := by
  obtain ⟨w1, h1, hx1, z1⟩ := hs
  obtain ⟨w2, h2, hx2, z2⟩ := ht
  have hm1 : Sub T (T.meet w1 w2) w1 := fun y hy => ((T.mem_meet w1 w2 y).1 hy).1
  have hm2 : Sub T (T.meet w1 w2) w2 := fun y hy => ((T.mem_meet w1 w2 y).1 hy).2
  have l : Sub T (T.meet w1 w2) u := fun y hy => h1 y (hm1 y hy)
  refine ⟨T.meet w1 w2, l, (T.mem_meet w1 w2 x).2 ⟨hx1, hx2⟩, ?_⟩
  rw [A.res_sub, ← A.trans h1 hm1 l s, ← A.trans h2 hm2 l t, z1, z2, A.res_zero, A.res_zero,
    A.sub_zero]

theorem zg_act {u : T.U} {s : A.M u} {x : T.X} (d : A.D u) (hs : ZeroGerm A u s x) :
    ZeroGerm A u (A.act u d s) x := by
  obtain ⟨w, hw, hx, hz⟩ := hs
  exact ⟨w, hw, hx, by rw [A.res_act, hz, A.act_zero]⟩

def avoid (T : Opens) (x : Nat → T.X) : Nat → T.U
  | 0 => T.whole
  | k + 1 => T.meet (avoid T x k) (T.withoutPoint (x k))

theorem mem_avoid (x : Nat → T.X) (k : Nat) (y : T.X) :
    T.mem (avoid T x k) y ↔ ∀ i, i < k → y ≠ x i := by
  induction k with
  | zero => simp only [avoid, T.all_mem, true_iff]; intro i hi; omega
  | succ k ih =>
    simp only [avoid, T.mem_meet, ih, T.mem_withoutPoint]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

def F (x : Nat → T.X) (n : Nat) : Subsheaf A where
  has u s := ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)
  zero u i _ hu := zg_zero A hu
  sub u s t hs ht i hi hu := zg_sub A (hs i hi hu) (ht i hi hu)
  act u d s hs i hi hu := zg_act A d (hs i hi hu)
  restrict u v h s hs i hi hv := zg_res A (hs i hi (h _ hv)) h hv
  glue u s H i hi hu := by
    obtain ⟨v, h, hv, hhas⟩ := H (x i) hu
    exact zg_of_res A h (hhas i hi hv)

end OMA.P_mo_475905

/-- The subsheaves "zero germ at x_i for i < n" are closed under all operations and gluing; restricting a section with nonzero germ at x_n to the open set avoiding x_0..x_(n-1) witnesses strictness. -/
theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x hinj hne
  refine ⟨OMA.P_mo_475905.F A x, fun n u s => Iff.rfl, fun n => ⟨?_, ?_⟩⟩
  · intro u s hs i hi hu
    exact hs i (Nat.lt_succ_of_lt hi) hu
  · obtain ⟨u0, hu0, s0, hs0⟩ := hne n
    let u := T.meet u0 (OMA.P_mo_475905.avoid T x n)
    have h : Sub T u u0 := fun y hy => ((T.mem_meet _ _ y).1 hy).1
    refine ⟨u, A.res h s0, ?_, ?_⟩
    · intro i hi hu
      have := ((OMA.P_mo_475905.mem_avoid x n (x i)).1 ((T.mem_meet _ _ _).1 hu).2) i hi
      exact absurd rfl this
    · intro hF
      have hun : T.mem u (x n) := by
        refine (T.mem_meet _ _ _).2 ⟨hu0, (OMA.P_mo_475905.mem_avoid x n (x n)).2 ?_⟩
        intro i hi heq
        have := hinj _ _ heq
        omega
      exact hs0 (OMA.P_mo_475905.zg_of_res A h (hF n (Nat.lt_succ_self n) hun))

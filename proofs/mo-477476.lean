import OMAStatements.S_mo_477476
import Mathlib

namespace OMA.Sol477476
open OMA.S_mo_477476 hiding SimpleGraph
abbrev SG := OMA.S_mo_477476.SimpleGraph

theorem cancel_self (R : CharZeroDomain) (x : R.Carrier) (h : x = R.add x x) : x = R.zero := by
  calc x = R.add R.zero x := (R.zero_add x).symm
    _ = R.add (R.add (R.neg x) x) x := by rw [R.add_left_neg]
    _ = R.add (R.neg x) (R.add x x) := R.add_assoc _ _ _
    _ = R.add (R.neg x) x := by rw [← h]
    _ = R.zero := R.add_left_neg x

instance i0 (R : CharZeroDomain) : Zero R.Carrier := ⟨R.zero⟩
instance i1 (R : CharZeroDomain) : One R.Carrier := ⟨R.one⟩
instance iadd (R : CharZeroDomain) : Add R.Carrier := ⟨R.add⟩
instance imul (R : CharZeroDomain) : Mul R.Carrier := ⟨R.mul⟩
instance ineg (R : CharZeroDomain) : Neg R.Carrier := ⟨R.neg⟩
instance isub (R : CharZeroDomain) : Sub R.Carrier := ⟨fun a b => R.add a (R.neg b)⟩
instance inat (R : CharZeroDomain) : NatCast R.Carrier := ⟨OMA.S_mo_477476.natCast R⟩

instance instCR (R : CharZeroDomain) : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib a b c := by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  mul_zero a := by
    show R.mul a R.zero = R.zero
    apply cancel_self
    rw [← R.left_distrib, R.add_zero]
  zero_mul a := by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]
    apply cancel_self
    rw [← R.left_distrib, R.add_zero]
  natCast_zero := rfl
  natCast_succ _ := rfl

section
variable (R : CharZeroDomain)
@[simp] theorem add_def (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] theorem mul_def (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] theorem neg_def (a : R.Carrier) : R.neg a = -a := rfl
@[simp] theorem zero_def : R.zero = 0 := rfl
@[simp] theorem one_def : R.one = 1 := rfl
@[simp] theorem sub_def (a b : R.Carrier) : sub R a b = a - b := rfl
@[simp] theorem natCast_def (k : Nat) : natCast R k = (k : R.Carrier) := rfl

instance instNT : Nontrivial R.Carrier := ⟨⟨1, 0, R.one_ne_zero⟩⟩
instance instNZD : NoZeroDivisors R.Carrier := ⟨fun {a b} h => R.mul_eq_zero a b h⟩
instance instCZ : CharZero R.Carrier := ⟨fun m n h => R.natCast_injective m n h⟩

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → R.Carrier), sumFin R f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFin_eq (fun i => f i.castSucc)]
    rfl

theorem evalQuad_eq {n : Nat} (p : QuadPoly n R) (x : Fin n → R.Carrier) :
    evalQuad p x = (∑ i, ∑ j, p.quad i j * (x i * x j)) + (∑ j, p.lin j * x j) + p.const := by
  simp only [evalQuad, sumFin_eq, add_def, mul_def]

theorem mem_allFin : ∀ {n : Nat} (i : Fin n), i ∈ allFin n
  | 0, i => i.elim0
  | n + 1, i => by
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    induction i using Fin.lastCases with
    | last => right; rfl
    | cast j => left; exact ⟨j, mem_allFin j, rfl⟩

theorem eval_vertex {n : Nat} (i : Fin n) (x : Fin n → R.Carrier) :
    evalQuad (vertexQuadPoly R i) x = x i * x i - x i := by
  rw [evalQuad_eq]
  simp [vertexQuadPoly, ite_and, sub_eq_add_neg]

theorem eval_edge {n : Nat} (u v : Fin n) (x : Fin n → R.Carrier) :
    evalQuad (edgeQuadPoly R u v) x = x u * x v := by
  rw [evalQuad_eq]
  simp [edgeQuadPoly, ite_and]

theorem eval_size {n : Nat} (k : Nat) (x : Fin n → R.Carrier) :
    evalQuad (sizeQuadPoly (n := n) R k) x = (∑ j, x j) - k := by
  rw [evalQuad_eq]
  simp [sizeQuadPoly, sub_eq_add_neg]

theorem sol_iff {n : Nat} (G : SG n) (k : Nat) (x : Fin n → R.Carrier) :
    IsSolution (misQuadSystem R G k) x ↔
      (∀ i, x i * x i - x i = 0) ∧ (∀ u v, G.adj u v = true → x u * x v = 0) ∧
        (∑ j, x j) - k = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun u v huv => ?_, ?_⟩
    · have := h (vertexQuadPoly R i) (by
        simp only [misQuadSystem, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨i, mem_allFin i, rfl⟩))
      rwa [eval_vertex] at this
    · have := h (edgeQuadPoly R u v) (by
        simp only [misQuadSystem, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_filter]
        exact Or.inl (Or.inr ⟨u, mem_allFin u, v, ⟨mem_allFin v, huv⟩, rfl⟩))
      rwa [eval_edge] at this
    · have := h (sizeQuadPoly R k) (by simp [misQuadSystem])
      rwa [eval_size] at this
  · rintro ⟨h1, h2, h3⟩ p hp
    simp only [misQuadSystem, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.mem_singleton] at hp
    rcases hp with ((⟨i, _, rfl⟩ | ⟨u, _, v, ⟨_, huv⟩, rfl⟩) | rfl)
    · rw [eval_vertex]; exact h1 i
    · rw [eval_edge]; exact h2 u v huv
    · rw [eval_size]; exact h3

theorem sum_indicator : ∀ {n : Nat} (S : Fin n → Bool),
    ∑ i, indicator R S i = (setSize S : R.Carrier)
  | 0, S => by simp [setSize]
  | n + 1, S => by
    rw [Fin.sum_univ_castSucc]
    have := sum_indicator (fun i => S i.castSucc)
    simp only [indicator] at this ⊢
    rw [this]
    simp only [setSize, Nat.cast_add]
    congr 1
    split <;> simp

theorem indicator_sol {n : Nat} (G : SG n) (k : Nat) (S : Fin n → Bool)
    (hS : IsIndependentSet G S) (hk : setSize S = k) :
    IsSolution (misQuadSystem R G k) (indicator R S) := by
  rw [sol_iff]
  refine ⟨fun i => ?_, fun u v huv => ?_, ?_⟩
  · simp only [indicator]; split <;> simp
  · rcases hS u v huv with h | h <;> simp [indicator, h]
  · rw [sum_indicator, hk]; simp

theorem sol_indicator {n : Nat} (G : SG n) (k : Nat) (x : Fin n → R.Carrier)
    (hx : IsSolution (misQuadSystem R G k) x) :
    ∃ S : Fin n → Bool, IsIndependentSet G S ∧ setSize S = k ∧ x = indicator R S := by
  classical
  rw [sol_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have h01 : ∀ i, x i = 0 ∨ x i = 1 := by
    intro i
    have : x i * (x i - 1) = 0 := by rw [mul_sub, mul_one]; exact h1 i
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  have hx : x = indicator R (fun i => decide (x i = 1)) := by
    funext i
    simp only [indicator]
    rcases h01 i with h | h
    · simp [h]
    · simp [h]
  refine ⟨fun i => decide (x i = 1), ?_, ?_, hx⟩
  · intro u v huv
    have := h2 u v huv
    rcases h01 u with hu | hu
    · left; simp [hu]
    · right; rw [hu, one_mul] at this; simp [this]
  · rw [hx, sum_indicator, sub_eq_zero] at h3
    exact_mod_cast h3

theorem sol_diag {n : Nat} (a b : Fin n → Fin n → R.Carrier) (x : Fin n → R.Carrier) :
    IsSolution (diagFamilySystem R a b) x ↔ ∀ i, evalQuad (diagFamilyEq R a b i) x = 0 := by
  constructor
  · intro h i
    exact h _ (List.mem_map.2 ⟨i, mem_allFin i, rfl⟩)
  · rintro h p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact h i

end

end OMA.Sol477476

open OMA.Sol477476 in
/-- Over a char-0 domain the vertex equations force 0/1 entries, so solutions are exactly
indicators of independent k-sets; the 2x2 families reduce to (x_i-1)^2=0 and (x_0-1)(x_1-1)=0. -/
theorem OMA.solution : type_of% @OMA.S_mo_477476.main := by
  refine ⟨fun R n G k => ⟨sol_indicator R G k, fun S hS hk => indicator_sol R G k S hS hk, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro S₁ S₂ h
    funext i
    have := congrFun h i
    simp only [OMA.S_mo_477476.indicator] at this
    cases h1 : S₁ i <;> cases h2 : S₂ i <;> simp_all
  · intro R n G k x y hx hy hxy
    obtain ⟨S, -, -, rfl⟩ := sol_indicator R G k x hx
    obtain ⟨T, -, -, rfl⟩ := sol_indicator R G k y hy
    have : ∃ i, S i ≠ T i := by
      by_contra h
      push Not at h
      exact hxy (by funext i; simp [OMA.S_mo_477476.indicator, h i])
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    simp only [sub_def, OMA.S_mo_477476.indicator]
    cases h1 : S i <;> cases h2 : T i <;> simp_all
  · intro R x
    have key : ∀ i : Fin 2,
        OMA.S_mo_477476.evalQuad (OMA.S_mo_477476.diagFamilyEq R (OMA.S_mo_477476.isolatedA R)
          (OMA.S_mo_477476.isolatedB R) i) x = (x i - 1) * (x i - 1) := by
      intro i
      rw [evalQuad_eq]
      fin_cases i <;>
        simp [OMA.S_mo_477476.diagFamilyEq, OMA.S_mo_477476.isolatedA,
          OMA.S_mo_477476.isolatedB, Fin.sum_univ_two] <;> ring
    rw [sol_diag]
    simp only [key, mul_self_eq_zero, sub_eq_zero, one_def]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  · intro R line
    refine ⟨fun t => ?_, fun t1 t2 h => ?_⟩
    · rw [sol_diag]
      intro i
      rw [evalQuad_eq]
      fin_cases i <;>
        simp [line, OMA.S_mo_477476.diagFamilyEq, OMA.S_mo_477476.sharedCompA,
          OMA.S_mo_477476.sharedCompB, Fin.sum_univ_two] <;> ring
    · have := congrFun h 1
      simp only [line] at this
      simpa using this
  · constructor
    · refine ⟨OMA.S_mo_477476.indicator _ ![true, false, true],
        indicator_sol _ _ _ _ (by unfold OMA.S_mo_477476.IsIndependentSet; decide) (by decide)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨S, hS, hk, -⟩ := sol_indicator _ _ 3 x hx
      have : ∀ S : Fin 3 → Bool, OMA.S_mo_477476.IsIndependentSet OMA.S_mo_477476.path3 S →
          OMA.S_mo_477476.setSize S = 3 → False := by
        unfold OMA.S_mo_477476.IsIndependentSet; decide
      exact this S hS hk

import OMAStatements.S_mo_176907
import Mathlib

namespace OMA.P_mo_176907

open OMA.S_mo_176907

instance instACG (G : AbGrp) : AddCommGroup G.car :=
  { @AddGroup.ofLeftAxioms G.car ⟨G.add⟩ ⟨G.neg⟩ ⟨G.zero⟩ G.add_assoc G.zero_add
      (fun a => (G.add_comm _ _).trans (G.add_neg_cancel a)) with
    add_comm := G.add_comm }

theorem add_eq (G : AbGrp) (x y : G.car) : G.add x y = x + y := rfl
theorem neg_eq (G : AbGrp) (x : G.car) : G.neg x = -x := rfl
theorem zero_eq (G : AbGrp) : G.zero = 0 := rfl
theorem sub_eq (G : AbGrp) (x y : G.car) : G.sub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

theorem nsmul_eq (G : AbGrp) (n : Nat) (x : G.car) : G.nsmul n x = n • x := by
  induction n with
  | zero => exact (zero_nsmul x).symm
  | succ n ih => exact (congrArg (fun y => G.add y x) ih).trans (succ_nsmul x n).symm

theorem zsmul_eq (G : AbGrp) (k : Int) (x : G.car) : G.zsmul k x = k • x := by
  cases k with
  | ofNat n => exact (nsmul_eq G n x).trans (natCast_zsmul x n).symm
  | negSucc n =>
    exact (congrArg G.neg (nsmul_eq G (n + 1) x)).trans (negSucc_zsmul x n).symm

theorem L1 {G : Type} [AddCommGroup G] (P X Q : G) (h : P + (-X + Q) = 0) : X = P + Q := by
  have e : X = P + Q - (P + (-X + Q)) := by abel
  rw [e, h, sub_zero]

/-! Part 1 -/

theorem b1_b2 (A : AssocAlg) (M : Bimodule A) (d : C2 A M) : b1 (b2 d) = M.ab.zero := by
  induction d with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k, m, a, b⟩ := h
    simp only [b1, b2, ih, add_eq, zsmul_eq, sub_eq, zero_eq, M.rsmul_mul, M.lsmul_mul,
      M.bimod_assoc]
    module

theorem b2_b3 (A : AssocAlg) (M : Bimodule A) (e : C3 A M) (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : eval1 N f (b2 (b3 e)) = N.zero := by
  induction e with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k, m, a, b, c⟩ := h
    simp only [b3, b2, eval1, ih, add_eq, zsmul_eq, zero_eq, M.rsmul_mul, M.lsmul_mul,
      M.bimod_assoc, A.mul_assoc]
    module

theorem trace_vanish (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car)
    (h : IsTrace N phi) (c : C1 A M) : phi (b1 c) = N.zero := by
  obtain ⟨hadd, htr⟩ := h
  have hadd' : ∀ x y, phi (x + y) = phi x + phi y := hadd
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M.ab.car →+ N.car, ∀ x, Φ x = phi x :=
    ⟨AddMonoidHom.mk' phi hadd', fun _ => rfl⟩
  induction c with
  | nil =>
    show phi 0 = 0
    rw [← hΦ, map_zero]
  | cons h t ih =>
    obtain ⟨k, m, a⟩ := h
    have ih' : phi (b1 t) = 0 := ih
    simp only [b1, add_eq, zsmul_eq, sub_eq, zero_eq]
    rw [hadd', ih', add_zero, ← hΦ, map_zsmul, map_sub, hΦ, hΦ, htr, sub_self, smul_zero]

theorem trace_of (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car)
    (hadd : IsAddHom M.ab N phi) (h : ∀ c : C1 A M, phi (b1 c) = N.zero) : IsTrace N phi := by
  have hadd' : ∀ x y, phi (x + y) = phi x + phi y := hadd
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M.ab.car →+ N.car, ∀ x, Φ x = phi x :=
    ⟨AddMonoidHom.mk' phi hadd', fun _ => rfl⟩
  refine ⟨hadd, fun m a => ?_⟩
  have h0 := h [(1, m, a)]
  have h1 : phi (M.rsmul m a - M.lsmul a m) = 0 := by
    simpa [b1, add_eq, zsmul_eq, sub_eq, zero_eq] using h0
  rw [← hΦ, map_sub, hΦ, hΦ] at h1
  exact sub_eq_zero.mp h1

theorem part1 : part1_complex_and_hh0 :=
  ⟨b1_b2, b2_b3, fun A M N phi hadd =>
    ⟨trace_of A M N phi hadd, fun h => trace_vanish A M N phi h⟩⟩

/-! Part 2 -/

theorem b1_comm (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym) (c : C1 A M) :
    b1 c = M.ab.zero := by
  have hs' : ∀ a m, M.lsmul a m = M.rsmul m a := hs
  induction c with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k, m, a⟩ := h
    simp only [b1, ih, hs', add_eq, zsmul_eq, sub_eq, zero_eq, sub_self, smul_zero, add_zero]

theorem kahler1_vanish (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym) (N : AbGrp)
    (omega : M.ab.car → A.ab.car → N.car) (hk : IsKahler1Form N omega) (d : C2 A M) :
    eval1 N omega (b2 d) = N.zero := by
  have hs' : ∀ a m, M.lsmul a m = M.rsmul m a := hs
  have hk' : ∀ m a b, omega m (A.mul a b)
      = omega (M.rsmul m a) b + omega (M.rsmul m b) a := hk.2
  induction d with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k, m, a, b⟩ := h
    simp only [b2, eval1, ih, add_eq, zsmul_eq, zero_eq, hs', hk']
    module

theorem kahler1_of (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym) (N : AbGrp)
    (omega : M.ab.car → A.ab.car → N.car) (hbi : IsBiAdd N omega)
    (h : ∀ d : C2 A M, eval1 N omega (b2 d) = N.zero) : IsKahler1Form N omega := by
  have hs' : ∀ a m, M.lsmul a m = M.rsmul m a := hs
  refine ⟨hbi, fun m a b => ?_⟩
  have h0 := h [(1, m, a, b)]
  have h1 : omega (M.rsmul m a) b + (-(omega m (A.mul a b)) + omega (M.rsmul m b) a) = 0 := by
    simpa [b2, eval1, add_eq, zsmul_eq, zero_eq, hs'] using h0
  exact L1 _ _ _ h1

theorem kahler2_vanish (A : AssocAlg) (M : Bimodule A) (hs : M.IsSym) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (hk : IsKahler2Form N eta) (e : C3 A M) :
    eval2 N eta (b3 e) = N.zero := by
  have hs' : ∀ a m, M.lsmul a m = M.rsmul m a := hs
  obtain ⟨-, -, hl1, hl2⟩ := hk
  have hl1' : ∀ m a b c, eta m (A.mul a b) c
      = eta (M.rsmul m a) b c + eta (M.rsmul m b) a c := hl1
  have hl2' : ∀ m a b c, eta m a (A.mul b c)
      = eta (M.rsmul m b) a c + eta (M.rsmul m c) a b := hl2
  induction e with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k, m, a, b, c⟩ := h
    simp only [b3, eval2, ih, add_eq, zsmul_eq, zero_eq, hs', hl1', hl2']
    module

theorem sh2_cycle (A : AssocAlg) (M : Bimodule A) (hc : A.IsComm) (hs : M.IsSym)
    (m : M.ab.car) (a b : A.ab.car) : InZ2 (sh2 (A := A) (M := M) m a b) := by
  have hs' : ∀ a m, M.lsmul a m = M.rsmul m a := hs
  intro N f _
  simp only [sh2, b2, eval1, add_eq, zsmul_eq, zero_eq, hs', hc b a]
  module

theorem sh2_eval (A : AssocAlg) (M : Bimodule A) (m : M.ab.car) (a b : A.ab.car) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (hk : IsKahler2Form N eta) :
    eval2 N eta (sh2 (A := A) (M := M) m a b) = N.add (eta m a b) (eta m a b) := by
  obtain ⟨⟨-, t2, t3⟩, halt, -, -⟩ := hk
  have t2' : ∀ m a1 a2 b, eta m (a1 + a2) b = eta m a1 b + eta m a2 b := t2
  have t3' : ∀ m a b1 b2, eta m a (b1 + b2) = eta m a b1 + eta m a b2 := t3
  have halt' : ∀ m a, eta m a a = 0 := halt
  have h := halt' m (a + b)
  simp only [t2', t3', halt', zero_add, add_zero] at h
  simp only [sh2, eval2, add_eq, zsmul_eq, zero_eq]
  rw [eq_neg_of_add_eq_zero_right h]
  module

theorem part2 : part2_hh1_hh2_hkr := by
  intro A M hc hs
  refine ⟨b1_comm A M hs, ?_, ?_, ?_⟩
  · intro N omega hbi
    exact ⟨kahler1_of A M hs N omega hbi, fun hk => kahler1_vanish A M hs N omega hk⟩
  · intro N eta hk
    exact kahler2_vanish A M hs N eta hk
  · intro m a b
    exact ⟨sh2_cycle A M hc hs m a b, fun N eta hk => sh2_eval A M m a b N eta hk⟩

/-! Part 3 -/

theorem pcomm (p q : Poly2) : poly2Alg.mul p q = poly2Alg.mul q p := by
  have h : (⟨p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.c * q.a,
        p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a⟩ : Poly2)
      = ⟨q.a * p.a, q.a * p.b + q.b * p.a, q.a * p.c + q.c * p.a,
        q.a * p.d + q.b * p.c + q.c * p.b + q.d * p.a⟩ := by
    rw [Poly2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  exact h

theorem pcomm' : poly2Alg.IsComm := fun p q => pcomm p q

theorem psym : (regularBimod poly2Alg).IsSym := fun a m => pcomm a m

theorem kahler1X : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m1 m2 a
    show (Poly2.a m1 + Poly2.a m2) * Poly2.b a
      = Poly2.a m1 * Poly2.b a + Poly2.a m2 * Poly2.b a
    ring
  · intro m a1 a2
    show Poly2.a m * (Poly2.b a1 + Poly2.b a2)
      = Poly2.a m * Poly2.b a1 + Poly2.a m * Poly2.b a2
    ring
  · intro m a b
    show Poly2.a m * (Poly2.a a * Poly2.b b + Poly2.b a * Poly2.a b)
      = (Poly2.a m * Poly2.a a) * Poly2.b b + (Poly2.a m * Poly2.a b) * Poly2.b a
    ring

theorem kahler2XY :
    IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro m1 m2 a b
    show (Poly2.a m1 + Poly2.a m2) * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
      = Poly2.a m1 * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
        + Poly2.a m2 * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
    ring
  · intro m a1 a2 b
    show Poly2.a m * ((Poly2.b a1 + Poly2.b a2) * Poly2.c b
        - (Poly2.c a1 + Poly2.c a2) * Poly2.b b)
      = Poly2.a m * (Poly2.b a1 * Poly2.c b - Poly2.c a1 * Poly2.b b)
        + Poly2.a m * (Poly2.b a2 * Poly2.c b - Poly2.c a2 * Poly2.b b)
    ring
  · intro m a b1 b2
    show Poly2.a m * (Poly2.b a * (Poly2.c b1 + Poly2.c b2)
        - Poly2.c a * (Poly2.b b1 + Poly2.b b2))
      = Poly2.a m * (Poly2.b a * Poly2.c b1 - Poly2.c a * Poly2.b b1)
        + Poly2.a m * (Poly2.b a * Poly2.c b2 - Poly2.c a * Poly2.b b2)
    ring
  · intro m a
    show Poly2.a m * (Poly2.b a * Poly2.c a - Poly2.c a * Poly2.b a) = 0
    ring
  · intro m a b c
    show Poly2.a m * ((Poly2.a a * Poly2.b b + Poly2.b a * Poly2.a b) * Poly2.c c
        - (Poly2.a a * Poly2.c b + Poly2.c a * Poly2.a b) * Poly2.b c)
      = (Poly2.a m * Poly2.a a) * (Poly2.b b * Poly2.c c - Poly2.c b * Poly2.b c)
        + (Poly2.a m * Poly2.a b) * (Poly2.b a * Poly2.c c - Poly2.c a * Poly2.b c)
    ring
  · intro m a b c
    show Poly2.a m * (Poly2.b a * (Poly2.a b * Poly2.c c + Poly2.c b * Poly2.a c)
        - Poly2.c a * (Poly2.a b * Poly2.b c + Poly2.b b * Poly2.a c))
      = (Poly2.a m * Poly2.a b) * (Poly2.b a * Poly2.c c - Poly2.c a * Poly2.b c)
        + (Poly2.a m * Poly2.a c) * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
    ring

theorem mtrace : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
  refine ⟨?_, ?_⟩
  · intro x y
    show (Mat2.m11 x + Mat2.m11 y) + (Mat2.m22 x + Mat2.m22 y)
      = (Mat2.m11 x + Mat2.m22 x) + (Mat2.m11 y + Mat2.m22 y)
    ring
  · intro m a
    show (Mat2.m11 m * Mat2.m11 a + Mat2.m12 m * Mat2.m21 a)
        + (Mat2.m21 m * Mat2.m12 a + Mat2.m22 m * Mat2.m22 a)
      = (Mat2.m11 a * Mat2.m11 m + Mat2.m12 a * Mat2.m21 m)
        + (Mat2.m21 a * Mat2.m12 m + Mat2.m22 a * Mat2.m22 m)
    ring

theorem part3 : part3_witnesses := by
  refine ⟨pcomm', psym, kahler1X, rfl, ?_, kahler2XY, ?_, rfl, ?_, ?_, ?_, mtrace, ?_⟩
  · rintro ⟨d, hd⟩
    have h := hd intAbGrp omegaX kahler1X.1
    have h0 := kahler1_vanish poly2Alg (regularBimod poly2Alg) psym intAbGrp omegaX kahler1X d
    have h1 : (1 : Int) = 0 := h.trans h0
    exact absurd h1 (by decide)
  · exact sh2_cycle poly2Alg (regularBimod poly2Alg) pcomm' psym _ _ _
  · rintro ⟨e, he⟩
    have h := he intAbGrp etaXY kahler2XY.1
    have h0 := kahler2_vanish poly2Alg (regularBimod poly2Alg) psym intAbGrp etaXY kahler2XY e
    have h1 : (2 : Int) = 0 := h.trans h0
    exact absurd h1 (by decide)
  · intro h
    have h1 : (1 : Int) = 0 := congrArg Mat2.m11 (h matE12 matE21)
    exact absurd h1 (by decide)
  · intro h
    have h1 : (1 : Int) = 0 := congrArg Mat2.m11 h
    exact absurd h1 (by decide)
  · intro c h
    have h0 := trace_vanish mat2Alg (regularBimod mat2Alg) intAbGrp matTrace mtrace c
    have h1 : (2 : Int) = 0 := (congrArg matTrace h).symm.trans h0
    exact absurd h1 (by decide)

end OMA.P_mo_176907

/-- Read each `AbGrp` as a Mathlib additive commutative group; the complex identities cancel
termwise by the bimodule laws (closed by `module`), the trace and Kaehler characterisations
follow by induction on formal chains, and the witnesses are integer computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_176907.main :=
  ⟨OMA.P_mo_176907.part1, OMA.P_mo_176907.part2, OMA.P_mo_176907.part3⟩

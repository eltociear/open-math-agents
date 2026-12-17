import OMAStatements.S_mo_219313
import Mathlib

namespace OMA.P_mo_219313
open OMA.S_mo_219313

def Car {m : Nat} (_A : FinAbGroup m) : Type := Fin m

instance carGrp {m : Nat} (A : FinAbGroup m) : CommGroup (Car A) :=
  { mul := A.mul, one := A.one, inv := A.inv, mul_assoc := A.mul_assoc, one_mul := A.one_mul,
    mul_one := fun a => (A.mul_comm a A.one).trans (A.one_mul a),
    inv_mul_cancel := A.mul_left_inv, mul_comm := A.mul_comm }

instance carFin {m : Nat} (A : FinAbGroup m) : Fintype (Car A) := inferInstanceAs (Fintype (Fin m))

lemma card_car {m : Nat} (A : FinAbGroup m) : Fintype.card (Car A) = m := Fintype.card_fin m

lemma lens (p : Nat) (hp : 2 ≤ p) (m : Nat) (A : FinAbGroup m) :
    ¬ IsDoubleIso (zmodGroup p (by omega)) A := by
  rintro ⟨tf, ivf, h1, h2, hhom⟩
  have hp0 : 0 < p := by omega
  let T : Fin p → Car A × Car A := tf
  have hT : ∀ x y, T ((zmodGroup p hp0).mul x y) = T x * T y := hhom
  have hcard : p = m * m := by
    have := Fintype.card_congr (⟨tf, ivf, h1, h2⟩ : Fin p ≃ Fin m × Fin m)
    simpa using this
  have hm2 : 2 ≤ m := by
    by_contra h
    interval_cases m <;> omega
  have hmp : m < p := by rw [hcard]; nlinarith
  have hT0 : T ⟨0, hp0⟩ = 1 := by
    have h := hT ⟨0, hp0⟩ ⟨0, hp0⟩
    have e : (zmodGroup p hp0).mul ⟨0, hp0⟩ ⟨0, hp0⟩ = ⟨0, hp0⟩ := by
      apply Fin.ext; simp [zmodGroup]
    rw [e] at h
    have h' : T ⟨0, hp0⟩ * 1 = T ⟨0, hp0⟩ * T ⟨0, hp0⟩ := by rw [mul_one]; exact h
    exact (mul_left_cancel h').symm
  have hpow : ∀ k : Nat, T ⟨k % p, Nat.mod_lt _ hp0⟩ = (T ⟨1, by omega⟩) ^ k := by
    intro k
    induction k with
    | zero => simpa using hT0
    | succ k ih =>
      have e : (zmodGroup p hp0).mul ⟨k % p, Nat.mod_lt _ hp0⟩ ⟨1, by omega⟩ =
          ⟨(k + 1) % p, Nat.mod_lt _ hp0⟩ := by
        apply Fin.ext; simp [zmodGroup, Nat.mod_add_mod]
      rw [← e, hT, ih, pow_succ]
  have hzm : (T ⟨1, by omega⟩) ^ m = 1 := by
    apply Prod.ext
    · rw [Prod.pow_fst, Prod.fst_one]
      have hc := pow_card_eq_one (x := (T ⟨1, by omega⟩).1)
      rwa [card_car] at hc
    · rw [Prod.pow_snd, Prod.snd_one]
      have hc := pow_card_eq_one (x := (T ⟨1, by omega⟩).2)
      rwa [card_car] at hc
  have hinj : Function.Injective T := fun x y h => by
    have := congrArg ivf h; rwa [h1, h1] at this
  have := hinj ((hpow m).trans (hzm.trans hT0.symm))
  have := congrArg Fin.val this
  simp only at this
  rw [Nat.mod_eq_of_lt hmp] at this
  omega

lemma csub1 (n : Nat) (v : Fin (2 * n)) :
    ((2 * n - v.val : Nat) : ZMod (2 * n)) = -((v.val : Nat) : ZMod (2 * n)) := by
  rw [Nat.cast_sub v.2.le, ZMod.natCast_self, zero_sub]

lemma csub2 (n x : Nat) (hn : 0 < n) :
    ((2 * n - x % (2 * n) : Nat) : ZMod (2 * n)) = -((x : Nat) : ZMod (2 * n)) := by
  rw [Nat.cast_sub (Nat.mod_lt _ (by omega)).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

lemma twoN (n : Nat) : (2 * (n : ZMod (2 * n))) = 0 := by
  have := ZMod.natCast_self (2 * n)
  push_cast at this
  exact this

lemma ofZ (a b c : Nat) (h : (a : ZMod c) = (b : ZMod c)) : a % c = b % c :=
  (ZMod.natCast_eq_natCast_iff' a b c).1 h

lemma ofZ0 (a c : Nat) (h : (a : ZMod c) = 0) : a % c = 0 := by
  have := (ZMod.natCast_eq_natCast_iff' a 0 c).1 (by simpa using h)
  simpa using this

lemma dic_assoc (n : Nat) (hn : 0 < n) (x y z : Dic n) :
    dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z) := by
  obtain ⟨xr, xb⟩ := x
  obtain ⟨yr, yb⟩ := y
  obtain ⟨zr, zb⟩ := z
  have t := twoN n
  cases xb <;> cases yb <;> cases zb <;>
    simp only [dicMul, Dic.mk.injEq, Fin.mk.injEq, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, and_true, add_zero] <;>
    apply ofZ <;>
    simp only [Nat.cast_add, csub1, csub2 n _ hn, ZMod.natCast_mod] <;>
    first
    | ring1
    | linear_combination t

def dicEquiv (n : Nat) : Dic n ≃ Fin (2 * n) × Bool :=
  ⟨fun d => (d.r, d.b), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance decEqDic (n : Nat) : DecidableEq (Dic n) := fun x y =>
  decidable_of_iff (dicEquiv n x = dicEquiv n y) (dicEquiv n).injective.eq_iff

instance fintypeDic (n : Nat) : Fintype (Dic n) := Fintype.ofEquiv _ (dicEquiv n).symm

lemma cancelG {m : Nat} (G : FinAbGroup m) (u v : Fin m) (h : G.mul u v = v) : u = G.one := by
  calc u = G.mul G.one u := (G.one_mul u).symm
    _ = G.mul (G.mul (G.inv v) v) u := by rw [G.mul_left_inv]
    _ = G.mul (G.inv v) (G.mul v u) := G.mul_assoc _ _ _
    _ = G.mul (G.inv v) (G.mul u v) := by rw [G.mul_comm v u]
    _ = G.one := by rw [h, G.mul_left_inv]

lemma L4 (n X c : Nat) : (2 * (X % (2 * n)) + c) % 4 = (2 * X + c) % 4 :=
  (((Nat.mod_modEq X (2 * n)).mul_left' 2).of_dvd (show 4 ∣ 2 * (2 * n) from Dvd.intro n (by ring))).add_right c

lemma L4' (n X : Nat) : (2 * (X % (2 * n))) % 4 = (2 * X) % 4 := by
  simpa using L4 n X 0

lemma L2 (n X : Nat) : X % (2 * n) % 2 = X % 2 := Nat.mod_mod_of_dvd X (Dvd.intro n rfl)

end OMA.P_mo_219313

open OMA.S_mo_219313 OMA.P_mo_219313 in
/-- Z/p ≅ A×A forces p = m² while every element of A×A has order dividing m; Dic axioms via
ZMod (2n) arithmetic; Q8 by computation; abelianization maps (r mod 2, b) and 2r+b mod 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_219313.main := by
  refine ⟨lens, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨dic_assoc n hn, ?_, ?_⟩
    · rintro ⟨r, b⟩
      simp [dicMul, dicOne, Nat.mod_eq_of_lt r.2]
    · rintro ⟨r, b⟩
      have t := twoN n
      cases b <;>
        simp only [dicMul, dicInv, dicOne, Dic.mk.injEq, Fin.mk.injEq, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_true, add_zero] <;>
        apply ofZ0 <;>
        simp only [Nat.cast_add, csub1, csub2 n _ hn, ZMod.natCast_mod] <;>
        first
        | ring1
        | linear_combination t
  · rintro n1 n2 h1 h2 hne ⟨f, g, hfg, hgf⟩
    have e := Fintype.card_congr ((dicEquiv n1).symm.trans
      ((⟨f, g, hfg, hgf⟩ : Dic n1 ≃ Dic n2).trans (dicEquiv n2)))
    simp at e
    omega
  · refine ⟨⟨⟨2, by omega⟩, false⟩, ⟨⟨1, by omega⟩, false⟩, ⟨⟨0, by omega⟩, true⟩,
      ⟨⟨1, by omega⟩, true⟩, ?_⟩
    dsimp only
    decide
  · rintro n hn m G f hf ⟨r, b⟩ ⟨hb, hr⟩
    simp only at hb hr
    subst hb
    let a : Dic n := ⟨⟨1, by omega⟩, false⟩
    let bb : Dic n := ⟨⟨0, by omega⟩, true⟩
    let a2 : Dic n := ⟨⟨2 % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩
    let ba : Dic n := ⟨⟨2 * n - 1, by omega⟩, true⟩
    let ab : Dic n := ⟨⟨1, by omega⟩, true⟩
    have e1 : dicMul n hn bb a = ba := by
      simp only [dicMul, bb, a, ba, Dic.mk.injEq, Fin.mk.injEq, Bool.not_false, and_true,
        Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : dicMul n hn a bb = ab := by
      simp only [dicMul, bb, a, ab, Dic.mk.injEq, Fin.mk.injEq, and_true, add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have e3 : dicMul n hn a2 ba = ab := by
      simp only [dicMul, a2, ba, ab, Dic.mk.injEq, Fin.mk.injEq, and_true]
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [Nat.mod_eq_of_lt (show 2 < 2 * n by omega),
          show 2 + (2 * n - 1) = 1 + 2 * n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · obtain rfl : n = 1 := by omega
        decide
    have ha2 : f a2 = G.one := by
      have hab : f ab = G.mul (f a2) (f ab) := by
        conv_lhs => rw [← e3]
        rw [hf, ← e1, hf, G.mul_comm (f bb) (f a), ← hf, e2]
      exact cancelG G _ _ hab.symm
    have hone : f (dicOne n hn) = G.one := by
      apply cancelG G _ (f (dicOne n hn))
      rw [← hf]
      congr 1
    have hs : ∀ s : Nat, f ⟨⟨(2 * s) % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩ = G.one := by
      intro s
      induction s with
      | zero => simpa [dicOne] using hone
      | succ s ih =>
        have : (⟨⟨(2 * (s + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩ : Dic n) =
            dicMul n hn ⟨⟨(2 * s) % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩ a2 := by
          simp only [dicMul, a2, Dic.mk.injEq, Fin.mk.injEq, and_true]
          rw [← Nat.add_mod]
          ring_nf
        rw [this, hf, ih, ha2, G.one_mul]
    have hx : (⟨r, false⟩ : Dic n) =
        ⟨⟨(2 * (r.val / 2)) % (2 * n), Nat.mod_lt _ (by omega)⟩, false⟩ := by
      simp only [Dic.mk.injEq, and_true]
      apply Fin.ext
      simp only
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hx]
    exact hs _
  · intro n hn hev
    dsimp only
    refine ⟨fun x => (⟨x.r.val % 2, Nat.mod_lt _ (by omega)⟩,
      ⟨if x.b then 1 else 0, by split <;> omega⟩), ?_, ?_, ?_⟩
    · rintro ⟨r1, b1⟩ ⟨r2, b2⟩
      have hr2 := r2.2
      cases b1 <;> cases b2 <;>
        simp only [dicMul, zmodGroup, Prod.mk.injEq, Fin.mk.injEq, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, L2, and_true] <;> omega
    · rintro ⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩
      interval_cases y1 <;> interval_cases y2
      · exact ⟨⟨⟨0, by omega⟩, false⟩, rfl⟩
      · exact ⟨⟨⟨0, by omega⟩, true⟩, rfl⟩
      · exact ⟨⟨⟨1, by omega⟩, false⟩, by simp [Nat.mod_eq_of_lt (show 1 < 2 by omega)]⟩
      · exact ⟨⟨⟨1, by omega⟩, true⟩, by simp⟩
    · rintro ⟨r, b⟩
      cases b <;> simp [inDicComm, zmodGroup, Fin.ext_iff]
  · intro n hn hodd
    dsimp only
    refine ⟨fun x => ⟨(2 * x.r.val + if x.b then 1 else 0) % 4, Nat.mod_lt _ (by omega)⟩,
      ?_, ?_, ?_⟩
    · rintro ⟨r1, b1⟩ ⟨r2, b2⟩
      have hr2 := r2.2
      cases b1 <;> cases b2 <;>
        simp only [dicMul, zmodGroup, Fin.mk.injEq, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, L4, L4', add_zero] <;> omega
    · rintro ⟨y, hy⟩
      interval_cases y
      · exact ⟨⟨⟨0, by omega⟩, false⟩, rfl⟩
      · exact ⟨⟨⟨0, by omega⟩, true⟩, rfl⟩
      · exact ⟨⟨⟨1, by omega⟩, false⟩, rfl⟩
      · exact ⟨⟨⟨1, by omega⟩, true⟩, rfl⟩
    · rintro ⟨r, b⟩
      cases b <;> simp [inDicComm, zmodGroup, Fin.ext_iff] <;> omega

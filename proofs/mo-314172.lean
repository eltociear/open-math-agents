import OMAStatements.S_mo_314172
import Mathlib

namespace OMA.P_mo_314172
open OMA.S_mo_314172

theorem sumFinInt_eq (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

theorem matMul_eq {m n k : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin k → Int) :
    matMul A B = ((Matrix.of A) * (Matrix.of B) : Matrix (Fin m) (Fin k) Int) := by
  funext i j; simp [matMul, sumFinInt_eq, Matrix.mul_apply]

theorem matId_eq (n : Nat) : matId n = (1 : Matrix (Fin n) (Fin n) Int) := by
  funext i j; simp [matId, Matrix.one_apply]

theorem matTrace_eq (n : Nat) (A : Fin n → Fin n → Int) :
    matTrace n A = Matrix.trace (Matrix.of A) := by
  simp [matTrace, sumFinInt_eq, Matrix.trace]

theorem trace_iso (M N : FinMat) (h : FinMatIso M N) :
    M.rank = N.rank ∧ matTrace M.rank M.mat = matTrace N.rank N.mat := by
  obtain ⟨r, A⟩ := M
  obtain ⟨r', B⟩ := N
  obtain ⟨h, P, Q, hPQ, hQP, hc⟩ := h
  dsimp at h
  subst h
  refine ⟨rfl, ?_⟩
  change matMul P Q = matId r at hPQ
  change matMul Q P = matId r at hQP
  change matMul P A = matMul B P at hc
  change matTrace r A = matTrace r B
  rw [matMul_eq, matId_eq] at hPQ hQP
  rw [matMul_eq, matMul_eq] at hc
  rw [matTrace_eq, matTrace_eq]
  have h3 : Matrix.of A = Matrix.of Q * (Matrix.of B * Matrix.of P) := by
    rw [← hc, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [h3, Matrix.trace_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]

theorem trace_tri {n m : Nat} (A : Fin n → Fin n → Int) (U : Fin n → Fin m → Int)
    (C : Fin m → Fin m → Int) :
    matTrace (n + m) (matBlockTri A U C) = matTrace n A + matTrace m C := by
  simp only [matTrace, sumFinInt_eq]
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [matBlockTri]
  · apply Finset.sum_congr rfl
    intro i _
    simp [matBlockTri]

def gAux (w : FinMat → Int) : Nat → AutoCW → Int
  | _, [] => 0
  | k, M :: rest => altSign k * w M + gAux w (k + 1) rest

theorem euler_eq (k : Nat) (X : AutoCW) :
    eulerCharAux k X = gAux (fun M => Int.ofNat M.rank) k X := by
  induction X generalizing k with
  | nil => rfl
  | cons M r ih => simp [eulerCharAux, gAux, ih]

theorem lef_eq (k : Nat) (X : AutoCW) :
    lefschetzAux k X = gAux (fun M => matTrace M.rank M.mat) k X := by
  induction X generalizing k with
  | nil => rfl
  | cons M r ih => simp [lefschetzAux, gAux, ih]

structure Good (w : FinMat → Int) : Prop where
  iso : ∀ M N, FinMatIso M N → w M = w N
  tri : ∀ (M N : FinMat) (U : Fin M.rank → Fin N.rank → Int),
    w ⟨M.rank + N.rank, matBlockTri M.mat U N.mat⟩ = w M + w N

theorem goodR : Good (fun M => Int.ofNat M.rank) where
  iso := fun M N h => by
    have := (trace_iso M N h).1
    simp [this]
  tri := fun M N U => by simp

theorem goodT : Good (fun M => matTrace M.rank M.mat) where
  iso := fun M N h => by
    obtain ⟨r, A⟩ := M
    obtain ⟨r', B⟩ := N
    obtain ⟨h1, h2⟩ := trace_iso _ _ h
    dsimp at h1
    subst h1
    exact h2
  tri := fun M N U => trace_tri _ _ _

theorem gAux_iso {w : FinMat → Int} (hw : Good w) (X Y : AutoCW) (k : Nat)
    (h : AutoCWIso X Y) : gAux w k X = gAux w k Y := by
  induction X generalizing Y k with
  | nil =>
    cases Y with
    | nil => rfl
    | cons N Ys => simp [AutoCWIso] at h
  | cons M Xs ih =>
    cases Y with
    | nil => simp [AutoCWIso] at h
    | cons N Ys =>
      simp only [AutoCWIso] at h
      simp only [gAux, hw.iso M N h.1, ih Ys (k + 1) h.2]

theorem gAux_add {w : FinMat → Int} (hw : Good w) (X Y : AutoCW) (k : Nat) :
    gAux w k (autoCWAdd X Y) = gAux w k X + gAux w k Y := by
  induction X generalizing Y k with
  | nil => simp [autoCWAdd, gAux]
  | cons M Xs ih =>
    cases Y with
    | nil => simp [autoCWAdd, gAux]
    | cons N Ys =>
      have h3 := hw.tri M N (fun _ _ => 0)
      simp only [autoCWAdd, gAux, ih Ys (k + 1), finMatAdd, matBlockDiag, h3]
      ring

theorem gAux_cof {w : FinMat → Int} (hw : Good w) (A B C : AutoCW) (k : Nat)
    (h : AutoCWCofiber A B C) : gAux w k B = gAux w k A + gAux w k C := by
  induction A generalizing B C k with
  | nil =>
    cases B with
    | nil =>
      cases C with
      | nil => simp [gAux]
      | cons N Cs => simp [AutoCWCofiber] at h
    | cons E Bs => cases C <;> simp [AutoCWCofiber] at h
  | cons M As ih =>
    cases B with
    | nil => cases C <;> simp [AutoCWCofiber] at h
    | cons E Bs =>
      cases C with
      | nil => simp [AutoCWCofiber] at h
      | cons N Cs =>
        simp only [AutoCWCofiber] at h
        obtain ⟨⟨U, hU⟩, h2⟩ := h
        simp only [gAux, ih Bs Cs (k + 1) h2, hw.iso _ _ hU, hw.tri]
        ring

def lw (w : FinMat → Int) : List (Bool × AutoCW) → Int
  | [] => 0
  | p :: r => (if p.1 then gAux w 0 p.2 else - gAux w 0 p.2) + lw w r

theorem lw_append (w : FinMat → Int) (a b : List (Bool × AutoCW)) :
    lw w (a ++ b) = lw w a + lw w b := by
  induction a with
  | nil => simp [lw]
  | cons p r ih => simp only [List.cons_append, lw, ih]; ring

theorem lw_rel {w : FinMat → Int} (hw : Good w) {a b : List (Bool × AutoCW)}
    (h : K0Rel a b) : lw w a = lw w b := by
  induction h with
  | cancel_tf X => simp [lw]
  | cancel_ft X => simp [lw]
  | comm a b => rw [lw_append, lw_append, add_comm]
  | congr_left c a b _ ih => rw [lw_append, lw_append, ih]
  | congr_right a b c _ ih => rw [lw_append, lw_append, ih]
  | iso X Y h => simp [lw, gAux_iso hw X Y 0 h]
  | coprod X Y => simp [lw, gAux_add hw X Y 0]
  | cofiber A B C h => simp [lw, gAux_cof hw A B C 0 h]

theorem lw_rep (w : FinMat → Int) (n : Nat) (s : Bool) (X : AutoCW) :
    lw w (List.replicate n (s, X)) = (n : Int) * (if s then gAux w 0 X else - gAux w 0 X) := by
  induction n with
  | zero => simp [lw]
  | succ n ih => simp only [List.replicate_succ, lw, ih]; push_cast; ring

def evK : K0AutoCW → Int := Quot.lift (lw (fun M => Int.ofNat M.rank)) (fun _ _ h => lw_rel goodR h)
def lK : K0AutoCW → Int :=
  Quot.lift (lw (fun M => matTrace M.rank M.mat)) (fun _ _ h => lw_rel goodT h)
def addK : K0AutoCW → K0AutoCW → K0AutoCW :=
  Quot.map₂ (fun a b => a ++ b) (fun a _ _ h => K0Rel.congr_left a _ _ h)
    (fun _ _ b h => K0Rel.congr_right _ _ b h)

theorem evK_add (a b : K0AutoCW) : evK (addK a b) = evK a + evK b := by
  induction a using Quot.ind
  induction b using Quot.ind
  exact lw_append _ _ _

theorem lK_add (a b : K0AutoCW) : lK (addK a b) = lK a + lK b := by
  induction a using Quot.ind
  induction b using Quot.ind
  exact lw_append _ _ _

theorem evK_class (X : AutoCW) : evK (k0Class X) = eulerChar X := by
  change lw _ [(true, X)] = _
  simp [lw, eulerChar, euler_eq]

theorem lK_class (X : AutoCW) : lK (k0Class X) = lefschetzNum X := by
  change lw _ [(true, X)] = _
  simp [lw, lefschetzNum, lef_eq]

theorem abs_help (q x : Int) :
    (q.natAbs : Int) * (if decide (0 ≤ q) = true then x else -x) = q * x := by
  rcases le_or_gt 0 q with h | h
  · simp [h, abs_of_nonneg h]
  · have h' : ¬ (0 ≤ q) := not_le.mpr h
    simp [h', abs_of_neg h]

theorem e1 : eulerChar cwPt = 1 := by decide
theorem e2 : eulerChar cwTwoSwap = 2 := by decide
theorem e3 : eulerChar cwTwoId = 2 := by decide
theorem l1 : lefschetzNum cwPt = 1 := by decide
theorem l2 : lefschetzNum cwTwoSwap = 0 := by decide
theorem l3 : lefschetzNum cwTwoId = 2 := by decide

theorem noInj : ¬ ∃ φ : K0AutoCW → Int,
    (∀ a b, φ (addK a b) = φ a + φ b) ∧ (∀ a b, φ a = φ b → a = b) := by
  rintro ⟨φ, hadd, hinj⟩
  have hz : φ (Quot.mk K0Rel []) = 0 := by
    have := hadd (Quot.mk K0Rel []) (Quot.mk K0Rel [])
    change φ (Quot.mk K0Rel []) = _ at this
    linarith
  have hneg : ∀ X : AutoCW, φ (Quot.mk K0Rel [(false, X)]) = - φ (Quot.mk K0Rel [(true, X)]) := by
    intro X
    have h1 := hadd (Quot.mk K0Rel [(true, X)]) (Quot.mk K0Rel [(false, X)])
    have h2 : addK (Quot.mk K0Rel [(true, X)]) (Quot.mk K0Rel [(false, X)]) = Quot.mk K0Rel [] :=
      Quot.sound (K0Rel.cancel_tf X)
    rw [h2, hz] at h1
    linarith
  have hs : ∀ (s : Bool) (X : AutoCW), φ (Quot.mk K0Rel [(s, X)]) =
      if s = true then φ (Quot.mk K0Rel [(true, X)]) else - φ (Quot.mk K0Rel [(true, X)]) := by
    intro s X
    cases s
    · simp [hneg]
    · simp
  have hrep : ∀ (n : Nat) (s : Bool) (X : AutoCW),
      φ (Quot.mk K0Rel (List.replicate n (s, X))) = (n : Int) * φ (Quot.mk K0Rel [(s, X)]) := by
    intro n s X
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have h1 := hadd (Quot.mk K0Rel [(s, X)]) (Quot.mk K0Rel (List.replicate n (s, X)))
      change φ (Quot.mk K0Rel (List.replicate (n + 1) (s, X))) = _ at h1
      rw [h1, ih]; push_cast; ring
  obtain ⟨p, hp⟩ : ∃ p, φ (Quot.mk K0Rel [(true, cwPt)]) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, φ (Quot.mk K0Rel [(true, cwTwoSwap)]) = q := ⟨_, rfl⟩
  have hA : φ (Quot.mk K0Rel (List.replicate q.natAbs (decide (0 ≤ q), cwPt))) = q * p := by
    rw [hrep, hs (decide (0 ≤ q)) cwPt, hp, abs_help]
  have hB : φ (Quot.mk K0Rel (List.replicate p.natAbs (decide (0 ≤ p), cwTwoSwap))) = p * q := by
    rw [hrep, hs (decide (0 ≤ p)) cwTwoSwap, hq, abs_help]
  have hAB : Quot.mk K0Rel (List.replicate q.natAbs (decide (0 ≤ q), cwPt)) =
      Quot.mk K0Rel (List.replicate p.natAbs (decide (0 ≤ p), cwTwoSwap)) := by
    apply hinj
    rw [hA, hB]; ring
  have hL : lw (fun M => matTrace M.rank M.mat) (List.replicate q.natAbs (decide (0 ≤ q), cwPt)) =
      lw (fun M => matTrace M.rank M.mat) (List.replicate p.natAbs (decide (0 ≤ p), cwTwoSwap)) :=
    congrArg lK hAB
  rw [lw_rep, lw_rep, abs_help, abs_help, ← lef_eq, ← lef_eq] at hL
  change q * lefschetzNum cwPt = p * lefschetzNum cwTwoSwap at hL
  rw [l1, l2] at hL
  have hE : lw (fun M => Int.ofNat M.rank) (List.replicate q.natAbs (decide (0 ≤ q), cwPt)) =
      lw (fun M => Int.ofNat M.rank) (List.replicate p.natAbs (decide (0 ≤ p), cwTwoSwap)) :=
    congrArg evK hAB
  rw [lw_rep, lw_rep, abs_help, abs_help, ← euler_eq, ← euler_eq] at hE
  change q * eulerChar cwPt = p * eulerChar cwTwoSwap at hE
  rw [e1, e2] at hE
  have hp0 : p = 0 := by linarith
  have h5 : Quot.mk K0Rel [(true, cwPt)] = Quot.mk K0Rel [] := by
    apply hinj
    rw [hp, hp0, hz]
  have h6 : evK (k0Class cwPt) = evK (Quot.mk K0Rel []) := congrArg evK h5
  rw [evK_class, e1] at h6
  have h7 : evK (Quot.mk K0Rel []) = 0 := rfl
  rw [h7] at h6
  exact one_ne_zero h6

theorem part3 (n : Nat) (le : Fin n → Fin n → Bool) (h1 : ∀ i, le i i = true)
    (h2 : ∀ i j, le i j = true → i.val ≤ j.val) :
    (∀ c1 c2 : Fin n → Int,
      posetIncidenceEval n le c1 = posetIncidenceEval n le c2 → c1 = c2) ∧
    (∀ v : Fin n → Int, ∃ c : Fin n → Int, posetIncidenceEval n le c = v) := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if le i j then 1 else 0
  have hev : ∀ c, posetIncidenceEval n le c = Matrix.vecMul c M := by
    intro c
    funext j
    simp only [posetIncidenceEval, sumFinInt_eq, Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hdet : M.det = 1 := by
    have ht : M.BlockTriangular id := by
      intro i j hij
      simp only [M, Matrix.of_apply]
      have h3 : le i j ≠ true := fun h => by
        have h4 := h2 i j h
        have h5 := Fin.lt_def.mp hij
        simp only [id] at h5
        omega
      simp [h3]
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [M, h1]
  have hu : IsUnit M.det := by rw [hdet]; exact isUnit_one
  constructor
  · intro c1 c2 h
    rw [hev, hev] at h
    have h3 := congrArg (fun v => Matrix.vecMul v M⁻¹) h
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu] using h3
  · intro v
    refine ⟨Matrix.vecMul v M⁻¹, ?_⟩
    rw [hev, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]

theorem inv1 : IsAutoCW cwPt := by
  intro M hM
  simp only [cwPt, List.mem_singleton] at hM
  subst hM
  exact ⟨matId 1, by decide, by decide⟩

theorem inv2 : IsAutoCW cwTwoId := by
  intro M hM
  simp only [cwTwoId, List.mem_singleton] at hM
  subst hM
  exact ⟨matId 2, by decide, by decide⟩

theorem inv3 : IsAutoCW cwTwoSwap := by
  intro M hM
  simp only [cwTwoSwap, List.mem_singleton] at hM
  subst hM
  exact ⟨swapMat2, by decide, by decide⟩

end OMA.P_mo_314172

open OMA.S_mo_314172 OMA.P_mo_314172 in
/-- Euler characteristic and Lefschetz number descend to the Grothendieck quotient by induction on the relations (trace is conjugation-invariant and additive on block-triangular matrices); independence of (ev, L) on a point and the swap kills any injective additive map to the integers; the incidence matrix is unitriangular. -/
theorem OMA.solution : type_of% @OMA.S_mo_314172.main := by
  refine ⟨⟨inv1, inv2, inv3, by decide⟩, ⟨evK, lK, addK, fun _ _ => rfl, evK_class, lK_class,
    evK_add, lK_add, ?_, ?_, ?_, noInj⟩, part3⟩
  · rw [evK_class, evK_class, e3, e2]
  · intro h
    have := congrArg lK h
    rw [lK_class, lK_class, l3, l2] at this
    exact absurd this (by decide)
  · intro h
    have h1 := h (k0Class cwTwoId) (k0Class cwTwoSwap) (by rw [evK_class, evK_class, e3, e2])
    have := congrArg lK h1
    rw [lK_class, lK_class, l3, l2] at this
    exact absurd this (by decide)

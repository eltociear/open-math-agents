import OMAStatements.S_mo_118124
import Mathlib

namespace OMA.P_mo_118124
open OMA.S_mo_118124

/-! Part 1 -/

theorem rec_heq {α : Sort _} {a b : α} {motive : (x : α) → a = x → Sort _} (t : motive a rfl)
    (h : a = b) : HEq (@Eq.rec α a motive t b h) t := by
  cases h; rfl

theorem smul_heq {G : Type} {grp : Elem2Grp G} (A : BigradedCommAlg grp) {l l' r r' : G}
    (hl : l = l') (hr : r = r') (a : Int) {u : A.carrier l r} {u' : A.carrier l' r'}
    (h : HEq u u') : HEq (A.smul a u) (A.smul a u') := by
  subst hl; subst hr; rw [eq_of_heq h]

theorem sq_one {G : Type} {grp : Elem2Grp G} (σ : SignCocycle grp) (g h : G) :
    σ.val g h * σ.val g h = 1 := by
  rcases σ.is_sign g h with e | e <;> rw [e] <;> norm_num

/-! Part 3 helpers -/

theorem intSumAux_mul (c : Int) : ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
    intSumAux k n h (fun i => c * f i) = c * intSumAux k n h f
  | 0, _, _, _ => by simp [intSumAux]
  | k + 1, n, h, f => by
    simp only [intSumAux]; rw [intSumAux_mul c k n _ f]; ring

theorem intSum_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum (fun i => c * f i) = c * intSum f := intSumAux_mul c n n _ f

theorem mm_smul {n : Nat} (a b : Int) (A B : Mat n) :
    matMul (matSmul a A) (matSmul b B) = matSmul (a * b) (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← intSum_mul]
  congr 1; funext k; ring

def P (i j : Fin 3) : Mat 4 := matMul (quatL i) (quatR j)

def MM (A B : Mat 4) (r c : Fin 4) : Int := intSum (fun k : Fin 4 => A r k * B k c)

theorem MM_eq (A B : Mat 4) (r c : Fin 4) : matMul A B r c = MM A B r c := rfl

theorem F1 : ∀ i j k l : Fin 3, ∀ r c : Fin 4,
    MM (P i j) (P k l) r c =
      (if i = k then -1 else 1) * (if j = l then -1 else 1) * MM (P k l) (P i j) r c := by
  decide

theorem F2 : ∀ i j k : Fin 3, ∀ r c : Fin 4,
    MM (P i k) (P j k) r c = MM (P i 0) (P j 0) r c := by decide

theorem F3 : ∀ i : Fin 3, ∀ r c : Fin 4, MM (P i 0) (P i 0) r c = if r = c then 1 else 0 := by decide

theorem F4 : ∀ i j k : Fin 3, ∀ r c : Fin 4,
    MM (P k i) (P k j) r c = MM (P 0 i) (P 0 j) r c := by decide

theorem F5 : ∀ i : Fin 3, ∀ r c : Fin 4, MM (P 0 i) (P 0 i) r c = if r = c then 1 else 0 := by decide


/-! Part 4 helpers -/

def sg (b : Bool) : Int := if b then -1 else 1

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> rfl
theorem sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> rfl
theorem sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> decide
theorem us_eq (n : Nat) (u v : BoolVec n) : upperSign n u v = sg (upperForm n u v) := rfl

theorem xx (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl

theorem bx_xor : ∀ (k m : Nat) (h : k ≤ m) (f g : Fin m → Bool),
    boolXorAux k m h (fun i => xor (f i) (g i)) = xor (boolXorAux k m h f) (boolXorAux k m h g)
  | 0, _, _, _, _ => rfl
  | k + 1, m, h, f, g => by
    simp only [boolXorAux]; rw [bx_xor k m _ f g]
    cases boolXorAux k m (Nat.le_of_succ_le h) f <;> cases boolXorAux k m (Nat.le_of_succ_le h) g <;>
      cases f ⟨k, h⟩ <;> cases g ⟨k, h⟩ <;> rfl

theorem bx_false : ∀ (k m : Nat) (h : k ≤ m), boolXorAux k m h (fun _ => false) = false
  | 0, _, _ => rfl
  | k + 1, m, h => by simp only [boolXorAux]; rw [bx_false k m _]; rfl

theorem bx_single (a : Fin m) (f : Fin m → Bool) (hf : ∀ i, i ≠ a → f i = false) :
    ∀ (k : Nat) (h : k ≤ m), boolXorAux k m h f = (decide (a.val < k) && f a)
  | 0, _ => by simp [boolXorAux]
  | k + 1, h => by
    simp only [boolXorAux]; rw [bx_single a f hf k _]
    by_cases hk : a.val = k
    · have e : (⟨k, h⟩ : Fin m) = a := Fin.ext hk.symm
      rw [e]; simp [hk]
    · have e : f ⟨k, h⟩ = false := hf _ (fun e => hk (by rw [← e]))
      rw [e]
      by_cases hl : a.val < k
      · have : a.val < k + 1 := by omega
        simp [hl, this]
      · have : ¬ a.val < k + 1 := by omega
        simp [hl, this]

theorem bs_single (a : Fin m) (f : Fin m → Bool) (hf : ∀ i, i ≠ a → f i = false) :
    boolXorSum f = f a := by
  unfold boolXorSum; rw [bx_single a f hf]; simp [a.isLt]

theorem uF_addL (n : Nat) (u u' v : BoolVec n) :
    upperForm n (boolVecAdd u u') v = xor (upperForm n u v) (upperForm n u' v) := by
  unfold upperForm boolXorSum boolVecAdd
  have e : ∀ i j : Fin n, (decide (i.val < j.val) && xor (u i) (u' i) && v j) =
      xor (decide (i.val < j.val) && u i && v j) (decide (i.val < j.val) && u' i && v j) := by
    intro i j
    cases decide (i.val < j.val) <;> cases u i <;> cases u' i <;> cases v j <;> rfl
  simp only [e, bx_xor]

theorem uF_addR (n : Nat) (u v v' : BoolVec n) :
    upperForm n u (boolVecAdd v v') = xor (upperForm n u v) (upperForm n u v') := by
  unfold upperForm boolXorSum boolVecAdd
  have e : ∀ i j : Fin n, (decide (i.val < j.val) && u i && xor (v j) (v' j)) =
      xor (decide (i.val < j.val) && u i && v j) (decide (i.val < j.val) && u i && v' j) := by
    intro i j
    cases decide (i.val < j.val) <;> cases u i <;> cases v j <;> cases v' j <;> rfl
  simp only [e, bx_xor]

theorem uF_zeroL (n : Nat) (v : BoolVec n) : upperForm n (fun _ => false) v = false := by
  unfold upperForm boolXorSum
  simp only [Bool.and_false, Bool.false_and]
  rw [bx_false]; exact bx_false _ _ _

theorem uF_zeroR (n : Nat) (u : BoolVec n) : upperForm n u (fun _ => false) = false := by
  unfold upperForm boolXorSum
  simp only [Bool.and_false]
  rw [bx_false]; exact bx_false _ _ _

theorem uF_basis (n : Nat) (a b : Fin n) :
    upperForm n (boolBasis a) (boolBasis b) = decide (a.val < b.val) := by
  unfold upperForm
  rw [bs_single a]
  · rw [bs_single b]
    · simp [boolBasis]
    · intro j hj; simp [boolBasis, hj]
  · intro i hi
    rw [bs_single b]
    · simp [boolBasis, hi]
    · intro j hj; simp [boolBasis, hj]

theorem bva_comm {n : Nat} (u v : BoolVec n) : boolVecAdd u v = boolVecAdd v u := by
  funext t; simp only [boolVecAdd]; cases u t <;> cases v t <;> rfl
theorem bva_assoc {n : Nat} (u v w : BoolVec n) :
    boolVecAdd (boolVecAdd u v) w = boolVecAdd u (boolVecAdd v w) := by
  funext t; simp only [boolVecAdd]; cases u t <;> cases v t <;> cases w t <;> rfl
theorem bva_left_comm {n : Nat} (u v w : BoolVec n) :
    boolVecAdd u (boolVecAdd v w) = boolVecAdd v (boolVecAdd u w) := by
  funext t; simp only [boolVecAdd]; cases u t <;> cases v t <;> cases w t <;> rfl
theorem bva_self_left {n : Nat} (u v : BoolVec n) : boolVecAdd u (boolVecAdd u v) = v := by
  funext t; simp only [boolVecAdd]; cases u t <;> cases v t <;> rfl
theorem bva_self {n : Nat} (u : BoolVec n) : boolVecAdd u u = fun _ => false := by
  funext t; simp only [boolVecAdd]; cases u t <;> rfl
theorem bva_zero {n : Nat} (u : BoolVec n) : boolVecAdd (fun _ => false) u = u := by
  funext t; simp only [boolVecAdd]; cases u t <;> rfl
theorem bva_zero' {n : Nat} (u : BoolVec n) : boolVecAdd u (fun _ => false) = u := by
  funext t; simp only [boolVecAdd]; cases u t <;> rfl

def upperCocycle (n : Nat) : SignCocycle (boolVecGrp n) where
  val := upperSign n
  is_sign g h := by unfold upperSign; split <;> simp
  norm_left g := by show sg _ = 1; rw [show (boolVecGrp n).zero = fun _ => false from rfl, uF_zeroL]; rfl
  norm_right g := by show sg _ = 1; rw [show (boolVecGrp n).zero = fun _ => false from rfl, uF_zeroR]; rfl
  cocycle g h k := by
    show sg _ * sg _ = sg _ * sg _
    rw [show (boolVecGrp n).add = boolVecAdd from rfl, ← sg_xor, ← sg_xor, uF_addL, uF_addR]
    congr 1
    cases upperForm n g h <;> cases upperForm n g k <;> cases upperForm n h k <;> rfl


/-! Part 4 main lemmas -/

theorem LL (n : Nat) (u v : BoolVec n) :
    regComp (leftTwistedReg n u) (leftTwistedReg n v) =
      regSmul (upperSign n v u) (leftTwistedReg n (boolVecAdd u v)) := by
  funext f x
  show upperSign n u x * (upperSign n v (boolVecAdd u x) * f (boolVecAdd v (boolVecAdd u x))) =
    upperSign n v u * (upperSign n (boolVecAdd u v) x * f (boolVecAdd (boolVecAdd u v) x))
  have hY : boolVecAdd (boolVecAdd u v) x = boolVecAdd v (boolVecAdd u x) := by
    rw [bva_assoc, bva_left_comm]
  have key : upperSign n u x * upperSign n v (boolVecAdd u x) =
      upperSign n v u * upperSign n (boolVecAdd u v) x := by
    simp only [us_eq, ← sg_xor, uF_addL, uF_addR]
    congr 1
    cases upperForm n u x <;> cases upperForm n v u <;> cases upperForm n v x <;> rfl
  rw [hY]; linear_combination (f (boolVecAdd v (boolVecAdd u x))) * key

theorem RR (n : Nat) (u v : BoolVec n) :
    regComp (rightTwistedReg n u) (rightTwistedReg n v) =
      regSmul (upperSign n u v) (rightTwistedReg n (boolVecAdd u v)) := by
  funext f x
  show upperSign n x u * (upperSign n (boolVecAdd x u) v * f (boolVecAdd (boolVecAdd x u) v)) =
    upperSign n u v * (upperSign n x (boolVecAdd u v) * f (boolVecAdd x (boolVecAdd u v)))
  have hY : boolVecAdd x (boolVecAdd u v) = boolVecAdd (boolVecAdd x u) v := by
    rw [bva_assoc]
  have key : upperSign n x u * upperSign n (boolVecAdd x u) v =
      upperSign n u v * upperSign n x (boolVecAdd u v) := by
    simp only [us_eq, ← sg_xor, uF_addL, uF_addR]
    congr 1
    cases upperForm n x u <;> cases upperForm n x v <;> cases upperForm n u v <;> rfl
  rw [hY]; linear_combination (f (boolVecAdd (boolVecAdd x u) v)) * key

theorem LR (n : Nat) (u v : BoolVec n) :
    regComp (leftTwistedReg n u) (rightTwistedReg n v) =
      regComp (rightTwistedReg n v) (leftTwistedReg n u) := by
  funext f x
  show upperSign n u x * (upperSign n (boolVecAdd u x) v * f (boolVecAdd (boolVecAdd u x) v)) =
    upperSign n x v * (upperSign n u (boolVecAdd x v) * f (boolVecAdd u (boolVecAdd x v)))
  have hY : boolVecAdd u (boolVecAdd x v) = boolVecAdd (boolVecAdd u x) v := by
    rw [bva_assoc]
  have key : upperSign n u x * upperSign n (boolVecAdd u x) v =
      upperSign n x v * upperSign n u (boolVecAdd x v) := by
    simp only [us_eq, ← sg_xor, uF_addL, uF_addR]
    congr 1
    cases upperForm n u x <;> cases upperForm n u v <;> cases upperForm n x v <;> rfl
  rw [hY]; linear_combination (f (boolVecAdd (boolVecAdd u x) v)) * key

def alt {n : Nat} (a b : Fin n) : Bool := xor (decide (a.val < b.val)) (decide (b.val < a.val))

theorem U_comm (n : Nat) (g : Mat n) (i j k l : Fin n) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (univOminus1Gen g i j) (univOminus1Gen g k l) f x =
      sg (xor (alt i k) (alt j l)) * regComp (univOminus1Gen g k l) (univOminus1Gen g i j) f x := by
  show g i j * (upperSign n (boolBasis i) x *
      (upperSign n (boolVecAdd (boolBasis i) x) (boolBasis j) *
        (g k l * (upperSign n (boolBasis k) (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j)) *
          (upperSign n (boolVecAdd (boolBasis k) (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j)))
              (boolBasis l) *
            f (boolVecAdd (boolVecAdd (boolBasis k)
              (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j))) (boolBasis l))))))) =
    sg (xor (alt i k) (alt j l)) *
    (g k l * (upperSign n (boolBasis k) x *
      (upperSign n (boolVecAdd (boolBasis k) x) (boolBasis l) *
        (g i j * (upperSign n (boolBasis i) (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l)) *
          (upperSign n (boolVecAdd (boolBasis i) (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l)))
              (boolBasis j) *
            f (boolVecAdd (boolVecAdd (boolBasis i)
              (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l))) (boolBasis j))))))))
  have hY : boolVecAdd (boolVecAdd (boolBasis i)
              (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l))) (boolBasis j) =
      boolVecAdd (boolVecAdd (boolBasis k)
              (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j))) (boolBasis l) := by
    simp only [bva_comm, bva_left_comm]
  have key : upperSign n (boolBasis i) x * upperSign n (boolVecAdd (boolBasis i) x) (boolBasis j) *
      upperSign n (boolBasis k) (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j)) *
      upperSign n (boolVecAdd (boolBasis k) (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j)))
        (boolBasis l) =
      sg (xor (alt i k) (alt j l)) * (upperSign n (boolBasis k) x *
        upperSign n (boolVecAdd (boolBasis k) x) (boolBasis l) *
        upperSign n (boolBasis i) (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l)) *
        upperSign n (boolVecAdd (boolBasis i) (boolVecAdd (boolVecAdd (boolBasis k) x) (boolBasis l)))
          (boolBasis j)) := by
    simp only [us_eq, ← sg_xor]
    congr 1
    simp only [uF_addL, uF_addR, uF_basis, alt]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, xx]
  rw [hY]
  linear_combination (g i j * g k l * f (boolVecAdd (boolVecAdd (boolBasis k)
              (boolVecAdd (boolVecAdd (boolBasis i) x) (boolBasis j))) (boolBasis l))) * key


/-! More Part 4 -/

theorem alt_self {n : Nat} (a : Fin n) : alt a a = false := by simp [alt]
theorem alt_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : alt a b = true := by
  have h' : a.val ≠ b.val := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h' with h1 | h1
  · simp [alt, h1, Nat.not_lt.2 h1.le]
  · simp [alt, h1, Nat.not_lt.2 h1.le]

theorem LRLR (n : Nat) (a b c d : BoolVec n) :
    regComp (regComp (leftTwistedReg n a) (rightTwistedReg n b))
      (regComp (leftTwistedReg n c) (rightTwistedReg n d)) =
    regSmul (upperSign n c a * upperSign n b d)
      (regComp (leftTwistedReg n (boolVecAdd a c)) (rightTwistedReg n (boolVecAdd b d))) := by
  funext f x
  show upperSign n a x * (upperSign n (boolVecAdd a x) b *
      (upperSign n c (boolVecAdd (boolVecAdd a x) b) *
        (upperSign n (boolVecAdd c (boolVecAdd (boolVecAdd a x) b)) d *
          f (boolVecAdd (boolVecAdd c (boolVecAdd (boolVecAdd a x) b)) d)))) =
    upperSign n c a * upperSign n b d * (upperSign n (boolVecAdd a c) x *
      (upperSign n (boolVecAdd (boolVecAdd a c) x) (boolVecAdd b d) *
        f (boolVecAdd (boolVecAdd (boolVecAdd a c) x) (boolVecAdd b d))))
  have hY : boolVecAdd (boolVecAdd (boolVecAdd a c) x) (boolVecAdd b d) =
      boolVecAdd (boolVecAdd c (boolVecAdd (boolVecAdd a x) b)) d := by
    simp only [bva_comm, bva_left_comm]
  have key : upperSign n a x * upperSign n (boolVecAdd a x) b *
      upperSign n c (boolVecAdd (boolVecAdd a x) b) *
      upperSign n (boolVecAdd c (boolVecAdd (boolVecAdd a x) b)) d =
      upperSign n c a * upperSign n b d * (upperSign n (boolVecAdd a c) x *
        upperSign n (boolVecAdd (boolVecAdd a c) x) (boolVecAdd b d)) := by
    simp only [us_eq, ← sg_xor]
    congr 1
    simp only [uF_addL, uF_addR]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  rw [hY]
  linear_combination (f (boolVecAdd (boolVecAdd c (boolVecAdd (boolVecAdd a x) b)) d)) * key

theorem LR_lin (n : Nat) (a b : BoolVec n) (β : Int) (h : BoolVec n → Int) (x : BoolVec n) :
    regComp (leftTwistedReg n a) (rightTwistedReg n b) (fun y => β * h y) x =
      β * regComp (leftTwistedReg n a) (rightTwistedReg n b) h x := by
  show upperSign n a x * (upperSign n (boolVecAdd a x) b * (β * h _)) =
    β * (upperSign n a x * (upperSign n (boolVecAdd a x) b * h _))
  ring

theorem Ucomp (n : Nat) (g : Mat n) (i j k l : Fin n) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (univOminus1Gen g i j) (univOminus1Gen g k l) f x =
      (g i j * g k l) * (upperSign n (boolBasis k) (boolBasis i) *
        upperSign n (boolBasis j) (boolBasis l) *
        regComp (leftTwistedReg n (boolVecAdd (boolBasis i) (boolBasis k)))
          (rightTwistedReg n (boolVecAdd (boolBasis j) (boolBasis l))) f x) := by
  show g i j * regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j))
    (fun y => g k l * regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l)) f y) x = _
  rw [LR_lin]
  have := congrFun (congrFun (LRLR n (boolBasis i) (boolBasis j) (boolBasis k) (boolBasis l)) f) x
  rw [show regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j))
    (regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l)) f) x =
    regComp (regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)))
      (regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l))) f x from rfl, this]
  show _ = _ * (_ * _ * _)
  simp only [regSmul]; ring

theorem us_bb (n : Nat) (k : Fin n) : upperSign n (boolBasis k) (boolBasis k) = 1 := by
  rw [us_eq, uF_basis]; simp [sg]

theorem us_zeroL (n : Nat) (v : BoolVec n) : upperSign n (fun _ => false) v = 1 := by
  show sg (upperForm n (fun _ => false) v) = 1
  rw [uF_zeroL]; rfl

theorem us_zeroR (n : Nat) (v : BoolVec n) : upperSign n v (fun _ => false) = 1 := by
  show sg (upperForm n v (fun _ => false)) = 1
  rw [uF_zeroR]; rfl

theorem R0 (n : Nat) (a : BoolVec n) :
    regComp (leftTwistedReg n a) (rightTwistedReg n (fun _ => false)) = leftTwistedReg n a := by
  funext h x
  show upperSign n a x * (upperSign n (boolVecAdd a x) (fun _ => false) *
    h (boolVecAdd (boolVecAdd a x) (fun _ => false))) = upperSign n a x * h (boolVecAdd a x)
  simp only [us_zeroR, bva_zero', one_mul]

theorem L0 (n : Nat) (T : RegEnd n) :
    regComp (leftTwistedReg n (fun _ => false)) T = T := by
  funext h x
  show upperSign n (fun _ => false) x * T h (boolVecAdd (fun _ => false) x) = T h x
  simp only [us_zeroL, bva_zero, one_mul]

theorem L0' (n : Nat) (f : BoolVec n → Int) (x : BoolVec n) :
    leftTwistedReg n (fun _ => false) f x = f x := by
  show upperSign n (fun _ => false) x * f (boolVecAdd (fun _ => false) x) = f x
  simp only [us_zeroL, bva_zero, one_mul]

theorem R0' (n : Nat) (f : BoolVec n → Int) (x : BoolVec n) :
    rightTwistedReg n (fun _ => false) f x = f x := by
  show upperSign n x (fun _ => false) * f (boolVecAdd x (fun _ => false)) = f x
  simp only [us_zeroR, bva_zero', one_mul]

theorem intSum_mul_right {n : Nat} (C : Int) (f : Fin n → Int) :
    intSum (fun i => f i * C) = intSum f * C := by
  rw [mul_comm, ← intSum_mul]; congr 1; funext i; ring

theorem orth4 (n : Nat) (g : Mat n) (hg : IsClassicalOrth g) :
    (∀ i j : Fin n,
      regSum (fun k : Fin n => regComp (univOminus1Gen g i k) (univOminus1Gen g j k)) =
        if i = j then regId n else regSmul 0 (regId n)) ∧
    (∀ i j : Fin n,
      regSum (fun k : Fin n => regComp (univOminus1Gen g k i) (univOminus1Gen g k j)) =
        if i = j then regId n else regSmul 0 (regId n)) := by
  constructor
  · intro i j
    funext f x
    show intSum (fun k => regComp (univOminus1Gen g i k) (univOminus1Gen g j k) f x) = _
    simp only [Ucomp, us_bb, bva_self, R0, mul_one]
    rw [intSum_mul_right, hg.1 i j]
    by_cases h : i = j
    · subst h; simp only [if_true, bva_self, L0', us_bb, one_mul]; rfl
    · simp only [h, if_false, zero_mul]; show (0 : Int) = 0 * f x; ring
  · intro i j
    funext f x
    show intSum (fun k => regComp (univOminus1Gen g k i) (univOminus1Gen g k j) f x) = _
    simp only [Ucomp, us_bb, bva_self, L0, one_mul]
    rw [intSum_mul_right, hg.2 i j]
    by_cases h : i = j
    · subst h; simp only [if_true, bva_self, R0', us_bb, one_mul]; rfl
    · simp only [h, if_false, zero_mul]; show (0 : Int) = 0 * f x; ring

theorem part4 : ∀ (n : Nat), 2 ≤ n →
      ∃ σ : SignCocycle (boolVecGrp n),
        (∀ u v, σ.val u v = upperSign n u v) ∧
        (∀ i j : Fin n, altBichar σ (boolBasis i) (boolBasis j) = if i = j then 1 else -1) ∧
        (∀ u v : BoolVec n,
          regComp (leftTwistedReg n u) (leftTwistedReg n v) =
            regSmul (σ.val v u) (leftTwistedReg n (boolVecAdd u v)) ∧
          regComp (rightTwistedReg n u) (rightTwistedReg n v) =
            regSmul (σ.val u v) (rightTwistedReg n (boolVecAdd u v)) ∧
          regComp (leftTwistedReg n u) (rightTwistedReg n v) =
            regComp (rightTwistedReg n v) (leftTwistedReg n u)) ∧
        (∀ (g : Mat n) (i j k l : Fin n),
          (i = k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j = l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
        (∀ (g : Mat n), IsClassicalOrth g →
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g i k) (univOminus1Gen g j k)) =
              if i = j then regId n else regSmul 0 (regId n)) ∧
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g k i) (univOminus1Gen g k j)) =
              if i = j then regId n else regSmul 0 (regId n))) ∧
        (∀ i j : Fin n,
          regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)) ≠
            regSmul 0 (regId n)) := by
  intro n _
  refine ⟨upperCocycle n, fun u v => rfl, ?_, fun u v => ⟨LL n u v, RR n u v, LR n u v⟩, ?_,
    orth4 n, ?_⟩
  · intro i j
    show upperSign n _ _ * upperSign n _ _ = _
    rw [us_eq, us_eq, uF_basis, uF_basis]
    by_cases h : i = j
    · subst h; simp [sg]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne h' with h1 | h1
      · simp [sg, h, h1, Nat.not_lt.2 h1.le]
      · simp [sg, h, h1, Nat.not_lt.2 h1.le]
  · intro g i j k l
    refine ⟨fun hik hjl => ?_, fun hik hjl => ?_, fun hik hjl => ?_⟩
    · funext f x; rw [U_comm]; subst hik; simp only [alt_self, alt_ne hjl]; show _ = - _; simp [sg]
    · funext f x; rw [U_comm]; subst hjl; simp only [alt_self, alt_ne hik]; show _ = - _; simp [sg]
    · funext f x; rw [U_comm]; simp only [alt_ne hik, alt_ne hjl]; simp [sg]
  · intro i j h
    have := congrFun (congrFun h (fun _ => 1)) (fun _ => false)
    change upperSign n (boolBasis i) (fun _ => false) *
      (upperSign n (boolVecAdd (boolBasis i) (fun _ => false)) (boolBasis j) * 1) = 0 * 1 at this
    rw [us_zeroR, us_eq] at this
    simp only [mul_one, one_mul] at this
    exact sg_ne _ this


/-! Part 1 assembly -/

theorem part1 (G : Type) (grp : Elem2Grp G) (σ : SignCocycle grp) (A : BigradedCommAlg grp) :
      (∀ {l1 r1 l2 r2 l3 r3} (x : A.carrier l1 r1) (y : A.carrier l2 r2) (z : A.carrier l3 r3),
        doiTakeuchiMul A σ (doiTakeuchiMul A σ x y) z =
          Eq.rec (Eq.rec (doiTakeuchiMul A σ x (doiTakeuchiMul A σ y z))
            (grp.add_assoc r1 r2 r3).symm) (grp.add_assoc l1 l2 l3).symm) ∧
      (∀ {l r} (x : A.carrier l r),
        doiTakeuchiMul A σ A.one x =
          Eq.rec (Eq.rec x (grp.zero_add r).symm) (grp.zero_add l).symm ∧
        doiTakeuchiMul A σ x A.one =
          Eq.rec (Eq.rec x ((grp.add_comm r grp.zero).trans (grp.zero_add r)).symm)
                 ((grp.add_comm l grp.zero).trans (grp.zero_add l)).symm) ∧
      (∀ l1 l2 k1 k2 r1 r2,
        comulTwistFactor σ l1 l2 k1 k2 r1 r2 = σ.val l1 l2 * σ.val r1 r2) ∧
      (∀ {l1 r1 l2 r2} (x : A.carrier l1 r1) (y : A.carrier l2 r2),
        doiTakeuchiMul A σ x y =
          Eq.rec (Eq.rec (A.smul (altBichar σ l1 l2 * altBichar σ r1 r2) (doiTakeuchiMul A σ y x))
            (grp.add_comm r2 r1)) (grp.add_comm l2 l1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l1 r1 l2 r2 l3 r3 x y z
    apply eq_of_heq
    rw [heq_eqRec_iff, heq_eqRec_iff]
    have hm := A.mul_assoc x y z
    have hm' : HEq (A.mul (A.mul x y) z) (A.mul x (A.mul y z)) := by
      rw [hm]; exact (rec_heq _ _).trans (rec_heq _ _)
    unfold doiTakeuchiMul
    rw [A.mul_smul_left, A.smul_mul_assoc, A.mul_smul_right, A.smul_mul_assoc]
    have hc : σ.val (grp.add l1 l2) l3 * σ.val (grp.add r1 r2) r3 * (σ.val l1 l2 * σ.val r1 r2) =
        σ.val l1 (grp.add l2 l3) * σ.val r1 (grp.add r2 r3) * (σ.val l2 l3 * σ.val r2 r3) := by
      have e1 := σ.cocycle l1 l2 l3
      have e2 := σ.cocycle r1 r2 r3
      calc _ = (σ.val l1 l2 * σ.val (grp.add l1 l2) l3) * (σ.val r1 r2 * σ.val (grp.add r1 r2) r3) := by ring
        _ = _ := by rw [e1, e2]; ring
    rw [hc]
    exact smul_heq A (grp.add_assoc l1 l2 l3) (grp.add_assoc r1 r2 r3) _ hm'
  · intro l r x
    constructor
    · unfold doiTakeuchiMul
      rw [σ.norm_left, σ.norm_left, one_mul, A.smul_one, A.one_mul]
    · unfold doiTakeuchiMul
      rw [σ.norm_right, σ.norm_right, one_mul, A.smul_one, A.mul_one]
  · intro l1 l2 k1 k2 r1 r2
    unfold comulTwistFactor
    linear_combination (σ.val l1 l2 * σ.val r1 r2) * sq_one σ k1 k2
  · intro l1 r1 l2 r2 x y
    apply eq_of_heq
    rw [heq_eqRec_iff, heq_eqRec_iff]
    have hm : HEq (A.mul x y) (A.mul y x) := by
      rw [A.mul_comm x y]; exact (rec_heq _ _).trans (rec_heq _ _)
    unfold doiTakeuchiMul
    rw [A.smul_mul_assoc]
    have hc : σ.val l1 l2 * σ.val r1 r2 =
        altBichar σ l1 l2 * altBichar σ r1 r2 * (σ.val l2 l1 * σ.val r2 r1) := by
      unfold altBichar
      linear_combination (-(σ.val l1 l2 * σ.val r1 r2)) * sq_one σ l2 l1 +
        (-(σ.val l1 l2 * σ.val r1 r2) * σ.val l2 l1 * σ.val l2 l1) * sq_one σ r2 r1
    rw [← hc]
    exact smul_heq A (grp.add_comm l1 l2) (grp.add_comm r1 r2) _ hm

/-! Part 2 -/

theorem part2 : (∀ a b c d : Int,
        let (A, B, C, D) := zakModel a b c d
        matMul A B = matNeg (matMul B A) ∧
        matMul A C = matNeg (matMul C A) ∧
        matMul B D = matNeg (matMul D B) ∧
        matMul C D = matNeg (matMul D C) ∧
        matMul B C = matMul C B ∧
        matMul A D = matMul D A ∧
        matAdd (matMul A D) (matMul B C) = matSmul (a * d - b * c) (matId 2)) ∧
      (∀ c0 c1 c2 c3 : Int,
        matAdd (matAdd (matSmul c0 (matId 2)) (matSmul c1 zakEA))
               (matAdd (matSmul c2 zakEB) (matSmul c3 (matMul zakEA zakEB))) = matZero 2 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  constructor
  · intro a b c d
    simp only [zakModel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, matNeg, matSmul, matAdd, matId, intSum, intSumAux, zakEA, zakEB] <;> ring
  · intro c0 c1 c2 c3 h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [matMul, matSmul, matAdd, matId, matZero, intSum, intSumAux, zakEA, zakEB] at h00 h01 h10 h11
    omega

/-! Part 3 -/

def PV (i j : Fin 3) (r c : Fin 4) : Int := MM (quatL i) (quatR j) r c

theorem O : ∀ i j k l : Fin 3,
    intSum (fun r : Fin 4 => intSum (fun c : Fin 4 => PV k l r c * PV i j r c)) =
      if i = k ∧ j = l then 4 else 0 := by decide

theorem isa {n : Nat} (f : Fin n → Int) : ∀ (k : Nat) (h : k ≤ n),
    intSumAux k n h f = ∑ i : Fin k, f ⟨i.val, by omega⟩
  | 0, h => by simp [intSumAux]
  | k + 1, h => by
    rw [intSumAux, isa f k, Fin.sum_univ_castSucc]
    simp

theorem intSum_eq {n : Nat} (f : Fin n → Int) : intSum f = ∑ i, f i := by
  unfold intSum; rw [isa]

theorem sum4 (F : Fin 3 → Fin 3 → Fin 4 → Fin 4 → Int) :
    ∑ i, ∑ j, ∑ r, ∑ c, F i j r c = ∑ r, ∑ c, ∑ i, ∑ j, F i j r c := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; ring

theorem bbmul (g : Mat 3) (a b c d : Fin 3) :
    matMul (banicaBichonGen g a b) (banicaBichonGen g c d) =
      matSmul (g a b * g c d) (matMul (P a b) (P c d)) := mm_smul _ _ _ _

theorem part3 : (∀ (g : Mat 3) (i j k l : Fin 3),
        (i = k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j = l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
      (∀ (g : Mat 3), IsClassicalOrth g →
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c)) =
            if i = j then matId 4 else matZero 4) ∧
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c)) =
            if i = j then matId 4 else matZero 4)) ∧
      (∀ (c : Fin 3 → Fin 3 → Int),
        (fun r c' => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
          c i j * matMul (quatL i) (quatR j) r c'))) = matZero 4 →
        ∀ i j : Fin 3, c i j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g i j k l
    refine ⟨fun hik hjl => ?_, fun hik hjl => ?_, fun hik hjl => ?_⟩
    · funext r c
      rw [bbmul, bbmul]
      simp only [matSmul, matNeg]
      rw [MM_eq, MM_eq, F1 i j k l r c, if_pos hik, if_neg hjl]; ring
    · funext r c
      rw [bbmul, bbmul]
      simp only [matSmul, matNeg]
      rw [MM_eq, MM_eq, F1 i j k l r c, if_neg hik, if_pos hjl]; ring
    · funext r c
      rw [bbmul, bbmul]
      simp only [matSmul]
      rw [MM_eq, MM_eq, F1 i j k l r c, if_neg hik, if_neg hjl]; ring
  · intro g hg
    constructor
    · intro i j
      funext r c
      have e : ∀ k, matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c =
          (g i k * g j k) * MM (P i 0) (P j 0) r c := by
        intro k; rw [bbmul]; simp only [matSmul]; rw [MM_eq, F2]
      simp only [e]
      rw [intSum_mul_right, hg.1 i j]
      by_cases h : i = j
      · subst h; simp only [if_true, one_mul]; rw [F3]; rfl
      · simp only [h, if_false, zero_mul]; rfl
    · intro i j
      funext r c
      have e : ∀ k, matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c =
          (g k i * g k j) * MM (P 0 i) (P 0 j) r c := by
        intro k; rw [bbmul]; simp only [matSmul]; rw [MM_eq, F4]
      simp only [e]
      rw [intSum_mul_right, hg.2 i j]
      by_cases h : i = j
      · subst h; simp only [if_true, one_mul]; rw [F5]; rfl
      · simp only [h, if_false, zero_mul]; rfl
  · intro c h i0 j0
    have hS : ∀ r c', ∑ i, ∑ j, c i j * PV i j r c' = 0 := by
      intro r c'
      have := congrFun (congrFun h r) c'
      simp only [intSum_eq, matZero] at this
      exact this
    have O' : ∀ i j, ∑ r, ∑ c', PV i0 j0 r c' * (c i j * PV i j r c') =
        c i j * (if i = i0 ∧ j = j0 then 4 else 0) := by
      intro i j
      rw [← O i j i0 j0, intSum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [intSum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c' _ => ?_)
      ring
    have key : 4 * c i0 j0 = 0 := by
      calc 4 * c i0 j0 = ∑ i, ∑ j, c i j * (if i = i0 ∧ j = j0 then 4 else 0) := by
            fin_cases i0 <;> fin_cases j0 <;> simp [Fin.sum_univ_succ] <;> ring
        _ = ∑ i, ∑ j, ∑ r, ∑ c', PV i0 j0 r c' * (c i j * PV i j r c') := by simp only [O']
        _ = ∑ r, ∑ c', ∑ i, ∑ j, PV i0 j0 r c' * (c i j * PV i j r c') := sum4 _
        _ = ∑ r, ∑ c', PV i0 j0 r c' * (∑ i, ∑ j, c i j * PV i j r c') := by
            simp only [Finset.mul_sum]
        _ = 0 := by simp [hS]
    omega

end OMA.P_mo_118124

open OMA.P_mo_118124 in
theorem OMA.solution : type_of% @OMA.S_mo_118124.main :=
  ⟨part1, part2, part3, part4⟩

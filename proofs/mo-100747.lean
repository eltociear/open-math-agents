import OMAStatements.S_mo_100747
import Mathlib

namespace OMA.P_mo_100747
open OMA.S_mo_100747

theorem intSumAux_eq : ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
    intSumAux k n h f = ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  | 0, _, _, _ => by simp [intSumAux]
  | k + 1, n, h, f => by
    rw [intSumAux, intSumAux_eq k n _ f, Fin.sum_univ_castSucc]
    rfl

theorem intSum_eq {n : Nat} (f : Fin n → Int) : intSum f = ∑ i, f i := by
  unfold intSum; rw [intSumAux_eq]

def bf {n : Nat} (M : Fin n → Fin n → Int) (α β : Fin n → Int) : Int :=
  ∑ i, ∑ j, M i j * α i * β j

def Em {n : Nat} {D : AffineDiagram n} (ori : Orientation D) (i j : Fin n) : Int :=
  (if i = j then 1 else 0) - (if ori.arrow i j then 1 else 0)

def Cm {n : Nat} (D : AffineDiagram n) (i j : Fin n) : Int :=
  2 * (if i = j then 1 else 0) - (if D.adj i j then 1 else 0)

variable {n : Nat} {D : AffineDiagram n}

theorem euler_eq (ori : Orientation D) (α β : Fin n → Int) :
    eulerForm ori α β = bf (Em ori) α β := by
  unfold eulerForm bf Em
  simp only [intSum_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem cartan_eq (α β : Fin n → Int) : cartanForm D α β = bf (Cm D) α β := by
  unfold cartanForm bf Cm
  simp only [intSum_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

theorem bf_comb_left (M : Fin n → Fin n → Int) (x y β : Fin n → Int) (a b : Int) :
    bf M (fun i => a * x i + b * y i) β = a * bf M x β + b * bf M y β := by
  unfold bf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem bf_comb_right (M : Fin n → Fin n → Int) (x y α : Fin n → Int) (a b : Int) :
    bf M α (fun i => a * x i + b * y i) = a * bf M α x + b * bf M α y := by
  unfold bf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem bf_sub_left (M : Fin n → Fin n → Int) (x y β : Fin n → Int) :
    bf M (fun i => x i - y i) β = bf M x β - bf M y β := by
  unfold bf
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem bf_sub_right (M : Fin n → Fin n → Int) (x y α : Fin n → Int) :
    bf M α (fun i => x i - y i) = bf M α x - bf M α y := by
  unfold bf
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem bf_basis_left (M : Fin n → Fin n → Int) (v : Fin n) (β : Fin n → Int) :
    bf M (basisVec v) β = ∑ j, M v j * β j := by
  unfold bf basisVec
  rw [Finset.sum_eq_single v]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem bf_basis_right (M : Fin n → Fin n → Int) (α : Fin n → Int) (v : Fin n) :
    bf M α (basisVec v) = ∑ i, M i v * α i := by
  unfold bf basisVec
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem bf_transpose (M : Fin n → Fin n → Int) (α β : Fin n → Int) :
    bf M β α = bf (fun i j => M j i) α β := by
  unfold bf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem bf_add_mat (M N : Fin n → Fin n → Int) (α β : Fin n → Int) :
    bf M α β + bf N α β = bf (fun i j => M i j + N i j) α β := by
  unfold bf
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem arrow_self (ori : Orientation D) (v : Fin n) : ori.arrow v v = false := by
  cases h : ori.arrow v v
  · rfl
  · have := ori.arrow_edge v v h; rw [D.adj_irrefl] at this; exact absurd this (by decide)

theorem Em_add (ori : Orientation D) (i j : Fin n) : Em ori i j + Em ori j i = Cm D i j := by
  unfold Em Cm
  by_cases hij : i = j
  · subst hij; simp [arrow_self, D.adj_irrefl]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, if_false]
    cases ha : D.adj i j
    · have h1 : ori.arrow i j = false := by
        cases h : ori.arrow i j
        · rfl
        · have := ori.arrow_edge i j h; rw [ha] at this; exact absurd this (by decide)
      have h2 : ori.arrow j i = false := by
        cases h : ori.arrow j i
        · rfl
        · have := ori.arrow_edge j i h; rw [D.adj_symm, ha] at this; exact absurd this (by decide)
      simp [h1, h2]
    · rcases ori.arrow_orient i j ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem euler_sym (ori : Orientation D) (α β : Fin n → Int) :
    eulerForm ori α β + eulerForm ori β α = cartanForm D α β := by
  rw [euler_eq, euler_eq, cartan_eq, bf_transpose (Em ori) α β, bf_add_mat]
  congr 1; funext i j; exact Em_add ori i j

theorem Cm_symm (i j : Fin n) : Cm D i j = Cm D j i := by
  unfold Cm; rw [D.adj_symm]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem cartan_symm (α β : Fin n → Int) : cartanForm D α β = cartanForm D β α := by
  rw [cartan_eq, cartan_eq, bf_transpose]
  congr 1; funext i j; exact Cm_symm j i

theorem Cm_delta (i : Fin n) : ∑ j, Cm D i j * (deltaVec D j) = 0 := by
  have hb := D.delta_balanced i
  rw [intSum_eq] at hb
  unfold Cm deltaVec
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linarith

theorem cartan_delta_right (α : Fin n → Int) : cartanForm D α (deltaVec D) = 0 := by
  rw [cartan_eq]; unfold bf
  apply Finset.sum_eq_zero; intro i _
  have := Cm_delta (D := D) i
  calc ∑ j, Cm D i j * α i * deltaVec D j = α i * ∑ j, Cm D i j * deltaVec D j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = 0 := by rw [this, mul_zero]

theorem cartan_delta_left (α : Fin n → Int) : cartanForm D (deltaVec D) α = 0 := by
  rw [cartan_symm]; exact cartan_delta_right α

theorem cartan_basis (u v : Fin n) : cartanForm D (basisVec u) (basisVec v) = Cm D u v := by
  rw [cartan_eq, bf_basis_left]
  unfold basisVec
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem Cm_self (u : Fin n) : Cm D u u = 2 := by
  unfold Cm; simp [D.adj_irrefl]

theorem Cm_adj (u v : Fin n) (h : D.adj u v = true) : Cm D u v = -1 := by
  have huv : u ≠ v := by
    intro e; subst e; rw [D.adj_irrefl] at h; exact absurd h (by decide)
  unfold Cm; simp [huv, h]

theorem euler_basis_delta (ori : Orientation D) (v : Fin n) :
    eulerForm ori (basisVec v) (deltaVec D) = (D.delta v : Int) - outDeltaSum ori v := by
  rw [euler_eq, bf_basis_left]
  unfold Em outDeltaSum deltaVec
  rw [intSum_eq]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem euler_basis_self (ori : Orientation D) (v : Fin n) :
    eulerForm ori (basisVec v) (basisVec v) = 1 := by
  rw [euler_eq, bf_basis_left]
  unfold basisVec
  rw [Finset.sum_eq_single v]
  · simp [Em, arrow_self]
  · intro j _ hj; simp [hj]
  · simp

theorem euler_delta_delta (ori : Orientation D) :
    eulerForm ori (deltaVec D) (deltaVec D) = 0 := by
  have := euler_sym ori (deltaVec D) (deltaVec D)
  rw [cartan_delta_right] at this
  linarith

theorem euler_delta_basis (ori : Orientation D) (v : Fin n) :
    eulerForm ori (deltaVec D) (basisVec v) = outDeltaSum ori v - (D.delta v : Int) := by
  have := euler_sym ori (basisVec v) (deltaVec D)
  rw [cartan_delta_right, euler_basis_delta] at this
  linarith

theorem E1 (ori : Orientation D) (v : Fin n) :
    eulerForm ori (basisVec v) (fun i => deltaVec D i - basisVec v i) =
      (D.delta v : Int) - outDeltaSum ori v - 1 := by
  rw [euler_eq, bf_sub_right, ← euler_eq, ← euler_eq, euler_basis_delta, euler_basis_self]

theorem E2 (ori : Orientation D) (v : Fin n) :
    eulerForm ori (fun i => deltaVec D i - basisVec v i) (basisVec v) =
      outDeltaSum ori v - (D.delta v : Int) - 1 := by
  rw [euler_eq, bf_sub_left, ← euler_eq, ← euler_eq, euler_delta_basis, euler_basis_self]

theorem crit (ori : Orientation D) (v : Fin n) :
    HasKroneckerEulerPairing ori v ↔
      outDeltaSum ori v = (D.delta v : Int) - 1 ∨ outDeltaSum ori v = (D.delta v : Int) + 1 := by
  simp only [HasKroneckerEulerPairing]
  rw [E1, E2]
  omega

theorem valence_out (ori : Orientation D) (v w : Fin n) (hv : ∀ u, D.adj v u = true ↔ u = w) :
    outDeltaSum ori v = if ori.arrow v w then (D.delta w : Int) else 0 := by
  unfold outDeltaSum
  rw [intSum_eq, Finset.sum_eq_single w]
  · intro u _ hu
    have : ori.arrow v u = false := by
      cases h : ori.arrow v u
      · rfl
      · exact absurd ((hv u).1 (ori.arrow_edge v u h)) hu
    simp [this]
  · simp

theorem valence_delta (v w : Fin n) (hv : ∀ u, D.adj v u = true ↔ u = w) :
    (D.delta w : Int) = 2 * (D.delta v : Int) := by
  have hb := D.delta_balanced v
  rw [intSum_eq, Finset.sum_eq_single w] at hb
  · rw [hb]; simp [(hv w).2 rfl]
  · intro u _ hu
    have : D.adj v u = false := by
      cases h : D.adj v u
      · rfl
      · exact absurd ((hv u).1 h) hu
    simp [this]
  · simp

theorem valence_obstruct (ori : Orientation D) (v w : Fin n)
    (hv : ∀ u, D.adj v u = true ↔ u = w) (h2 : 2 ≤ D.delta v) : ¬ HasKroneckerEulerPairing ori v := by
  rw [crit, valence_out ori v w hv, valence_delta v w hv]
  have : (2 : Int) ≤ D.delta v := by exact_mod_cast h2
  split <;> omega

theorem parity_obstruct (ori : Orientation D) (v : Fin n)
    (hp : ∀ w, D.adj v w = true → (2 : Int) ∣ (D.delta w : Int))
    (hodd : ¬ (2 : Int) ∣ ((D.delta v : Int) + 1)) : ¬ HasKroneckerEulerPairing ori v := by
  rw [crit]
  have : (2 : Int) ∣ outDeltaSum ori v := by
    unfold outDeltaSum; rw [intSum_eq]
    apply Finset.dvd_sum; intro w _
    split
    · rename_i h; exact hp w (ori.arrow_edge v w h)
    · exact dvd_zero _
  omega

/-! Weyl reflections -/

theorem cartan_comb_left (x y β : Fin n → Int) (a b : Int) :
    cartanForm D (fun i => a * x i + b * y i) β = a * cartanForm D x β + b * cartanForm D y β := by
  rw [cartan_eq, cartan_eq, cartan_eq, bf_comb_left]

theorem cartan_comb_right (x y α : Fin n → Int) (a b : Int) :
    cartanForm D α (fun i => a * x i + b * y i) = a * cartanForm D α x + b * cartanForm D α y := by
  rw [cartan_eq, cartan_eq, cartan_eq, bf_comb_right]

theorem euler_comb_left (ori : Orientation D) (x y β : Fin n → Int) (a b : Int) :
    eulerForm ori (fun i => a * x i + b * y i) β = a * eulerForm ori x β + b * eulerForm ori y β := by
  rw [euler_eq, euler_eq, euler_eq, bf_comb_left]

theorem euler_comb_right (ori : Orientation D) (x y α : Fin n → Int) (a b : Int) :
    eulerForm ori α (fun i => a * x i + b * y i) = a * eulerForm ori α x + b * eulerForm ori α y := by
  rw [euler_eq, euler_eq, euler_eq, bf_comb_right]

theorem refl_comb (u : Fin n) (x y : Fin n → Int) (a b : Int) :
    weylReflect D u (fun i => a * x i + b * y i) =
      fun i => a * weylReflect D u x i + b * weylReflect D u y i := by
  funext i; unfold weylReflect; rw [cartan_comb_left]; ring

theorem word_comb (w : List (Fin n)) (x y : Fin n → Int) (a b : Int) :
    weylWord D w (fun i => a * x i + b * y i) =
      fun i => a * weylWord D w x i + b * weylWord D w y i := by
  induction w with
  | nil => rfl
  | cons u us ih => simp only [weylWord]; rw [ih, refl_comb]

theorem refl_delta (u : Fin n) : weylReflect D u (deltaVec D) = deltaVec D := by
  funext i; unfold weylReflect; rw [cartan_delta_left]; ring

theorem word_delta (w : List (Fin n)) : weylWord D w (deltaVec D) = deltaVec D := by
  induction w with
  | nil => rfl
  | cons u us ih => simp only [weylWord]; rw [ih, refl_delta]

theorem refl_invol (u : Fin n) (α : Fin n → Int) : weylReflect D u (weylReflect D u α) = α := by
  have h : weylReflect D u α = fun i => 1 * α i + (-cartanForm D α (basisVec u)) * basisVec u i := by
    funext i; unfold weylReflect; ring
  have hc : cartanForm D (basisVec u) (basisVec u) = 2 := by rw [cartan_basis, Cm_self]
  funext i
  rw [h]; unfold weylReflect; rw [cartan_comb_left, hc]; ring

theorem refl_cartan (u : Fin n) (α β : Fin n → Int) :
    cartanForm D (weylReflect D u α) (weylReflect D u β) = cartanForm D α β := by
  have h : ∀ γ, weylReflect D u γ =
      fun i => 1 * γ i + (-cartanForm D γ (basisVec u)) * basisVec u i := by
    intro γ; funext i; unfold weylReflect; ring
  have hc : cartanForm D (basisVec u) (basisVec u) = 2 := by rw [cartan_basis, Cm_self]
  rw [h α, h β, cartan_comb_left, cartan_comb_right, cartan_comb_right, hc,
    cartan_symm (basisVec u) β]
  ring

theorem word_cartan (w : List (Fin n)) (α β : Fin n → Int) :
    cartanForm D (weylWord D w α) (weylWord D w β) = cartanForm D α β := by
  induction w with
  | nil => rfl
  | cons u us ih => simp only [weylWord]; rw [refl_cartan, ih]

theorem refl_swap (u v : Fin n) (h : D.adj u v = true) :
    weylReflect D u (weylReflect D v (basisVec u)) = basisVec v := by
  have hvu : D.adj v u = true := by rw [D.adj_symm]; exact h
  have h1 : weylReflect D v (basisVec u) = fun i => 1 * basisVec u i + 1 * basisVec v i := by
    funext i; unfold weylReflect; rw [cartan_basis, Cm_adj u v h]; ring
  funext i
  rw [h1]; unfold weylReflect
  rw [cartan_comb_left, cartan_basis, cartan_basis, Cm_self, Cm_adj v u hvu]
  ring

theorem word_append (l1 l2 : List (Fin n)) (α : Fin n → Int) :
    weylWord D (l1 ++ l2) α = weylWord D l1 (weylWord D l2 α) := by
  induction l1 with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append, weylWord]; rw [ih]

theorem path_basis : ∀ (p : List (Fin n)) (u v : Fin n), IsAdjPath D p → p.head? = some u →
    p.getLast? = some v → weylWord D (pathWeylWord p) (basisVec u) = basisVec v
  | [], _, _, h, _, _ => h.elim
  | [x], u, v, _, hu, hv => by
    simp at hu hv; subst hu; subst hv; rfl
  | x :: y :: rest, u, v, h, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxy, hrest⟩ := h
    have hv' : (y :: rest).getLast? = some v := by
      rw [List.getLast?_cons_cons] at hv; exact hv
    simp only [pathWeylWord]
    rw [word_append]
    show weylWord D (pathWeylWord (y :: rest)) (weylReflect D x (weylReflect D y (basisVec x))) = _
    rw [refl_swap x y hxy]
    exact path_basis (y :: rest) y v hrest rfl hv'

theorem ve_eq (v : Fin n) (a b : Int) :
    vertexEmbed D v a b = fun i => a * deltaVec D i + (b - a) * basisVec v i := by
  funext i; unfold vertexEmbed; ring

theorem path_ve (p : List (Fin n)) (u v : Fin n) (h : IsAdjPath D p) (hu : p.head? = some u)
    (hv : p.getLast? = some v) (a b : Int) :
    weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b := by
  rw [ve_eq, ve_eq, word_comb, word_delta, path_basis p u v h hu hv]

/-! Concrete diagrams -/

def E6D : AffineDiagram 7 := ⟨adjE6Hat, by decide, by decide, deltaE6Hat, by decide, by decide⟩
def E7D : AffineDiagram 8 := ⟨adjE7Hat, by decide, by decide, deltaE7Hat, by decide, by decide⟩
def E8D : AffineDiagram 9 := ⟨adjE8Hat, by decide, by decide, deltaE8Hat, by decide, by decide⟩

def ofRank (D : AffineDiagram n) (f : Fin n → Nat) (hf : ∀ u v, D.adj u v = true → f u ≠ f v) :
    Orientation D where
  arrow u v := D.adj u v && decide (f u < f v)
  arrow_edge u v h := by simp only [Bool.and_eq_true] at h; exact h.1
  arrow_orient u v h := by
    have hne := hf u v h
    have hs : D.adj v u = true := by rw [D.adj_symm]; exact h
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · left; simp [h, hs, h1, Nat.not_lt.2 h1.le]
    · right; simp [h, hs, h1, Nat.not_lt.2 h1.le]

def rk (v : Fin n) (o : Option (Fin n)) (u : Fin n) : Nat :=
  if u = v then n else if some u = o then 3 * n else u.val

theorem ok_of (D : AffineDiagram n) (v : Fin n) (o : Option (Fin n))
    (hf : ∀ a b, D.adj a b = true → rk v o a ≠ rk v o b)
    (hout : outDeltaSum (ofRank D (rk v o) hf) v = (D.delta v : Int) - 1 ∨
      outDeltaSum (ofRank D (rk v o) hf) v = (D.delta v : Int) + 1) :
    ∃ ori : Orientation D, HasKroneckerEulerPairing ori v :=
  ⟨_, (crit _ v).2 hout⟩

end OMA.P_mo_100747

open OMA.P_mo_100747 OMA.S_mo_100747 in
/-- Euler/Cartan forms are written as matrix bilinear forms; the Kronecker pairing at `v` reduces to
`outDeltaSum = δ_v ± 1`, decided by explicit orientations or by valence-one / parity obstructions;
BGP reflections `s_u s_v` move `e_u` to `e_v` along paths while fixing `δ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_100747.main := by
  refine ⟨fun n D ori => ⟨fun α β => euler_sym ori α β, fun v => ⟨?_, ?_, ?_, ?_, crit ori v, ?_⟩⟩,
    ⟨E6D, E7D, E8D, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩,
    fun n D => ⟨fun u α β => ⟨refl_invol u α, refl_cartan u α β, refl_delta u⟩,
      fun u v h => refl_swap u v h,
      fun u v p hp hu hv => ⟨fun α β => word_cartan _ α β, fun a b => path_ve p u v hp hu hv a b⟩⟩,
    ?_, ?_⟩
  · -- injectivity
    intro a1 b1 a2 b2 h
    have hn : ∃ w : Fin n, w ≠ v := by
      by_contra hc
      push_neg at hc
      have hb := D.delta_balanced v
      rw [intSum_eq, Finset.sum_eq_single v] at hb
      · rw [D.adj_irrefl] at hb; simp at hb; have := D.delta_pos v; omega
      · intro w _ hw; exact absurd (hc w) hw
      · simp
    obtain ⟨w, hw⟩ := hn
    have hwv := congrFun h w
    have hvv := congrFun h v
    unfold vertexEmbed basisVec deltaVec at hwv hvv
    simp only [hw, if_false, if_true, sub_zero, mul_zero, add_zero] at hwv hvv
    have hpos : (0 : Int) < D.delta w := by have := D.delta_pos w; omega
    have ha : a1 = a2 := mul_right_cancel₀ (ne_of_gt hpos) hwv
    subst ha
    exact ⟨rfl, by linarith⟩
  · funext i; unfold vertexEmbed; ring
  · intro a1 b1 a2 b2
    have hd : ∀ v' : Fin n, vertexEmbed D v' = fun a b i => a * deltaVec D i + (b - a) * basisVec v' i :=
      fun v' => by funext a b i; unfold vertexEmbed; ring
    rw [hd, cartan_comb_left, cartan_comb_right, cartan_comb_right]
    simp only [cartan_delta_right, cartan_delta_left, cartan_basis, Cm_self]
    unfold kroneckerCartan; ring
  · intro a1 b1 a2 b2
    have hd : ∀ v' : Fin n, vertexEmbed D v' = fun a b i => a * deltaVec D i + (b - a) * basisVec v' i :=
      fun v' => by funext a b i; unfold vertexEmbed; ring
    rw [hd, euler_comb_left, euler_comb_right, euler_comb_right]
    simp only [euler_delta_delta, euler_delta_basis, euler_basis_delta, euler_basis_self]
    unfold kroneckerEuler; ring
  · intro w hv h2
    refine ⟨valence_obstruct ori v w hv h2, ?_⟩
    intro homXY extXY homYX extYX hXY hYX ⟨h0, h0'⟩
    rw [E1, valence_out ori v w hv, valence_delta v w hv] at hXY
    rw [show (fun i => deltaVec D i - basisVec v i) = (fun i => deltaVec D i - basisVec v i) from rfl,
      E2, valence_out ori v w hv, valence_delta v w hv] at hYX
    have : (2 : Int) ≤ D.delta v := by exact_mod_cast h2
    subst h0; subst h0'
    split at hXY <;> split at hYX <;> omega
  · intro v
    fin_cases v
    · exact ok_of E6D _ (some 1) (by decide) (by decide)
    · exact ok_of E6D _ (some 2) (by decide) (by decide)
    · exact ok_of E6D _ none (by decide) (by decide)
    · exact ok_of E6D _ (some 4) (by decide) (by decide)
    · exact ok_of E6D _ none (by decide) (by decide)
    · exact ok_of E6D _ (some 6) (by decide) (by decide)
    · exact ok_of E6D _ none (by decide) (by decide)
  · intro v
    fin_cases v
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ none (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ (some 0) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ (some 1) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ (some 2) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ (some 5) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ (some 6) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E7D _ none (by decide) (by decide)⟩
    · refine ⟨fun ⟨ori, h⟩ => absurd h (valence_obstruct ori _ 3 (by decide) (by decide)),
        fun h => absurd rfl h⟩
  · intro ori
    simp only []
    rw [E1, E2, valence_out ori _ 3 (by decide)]
    split_ifs
    · left; constructor <;> decide
    · right; constructor <;> decide
  · intro v
    fin_cases v
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ none (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ (some 0) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ (some 1) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ (some 2) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ (some 3) (by decide) (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => ok_of E8D _ (some 4) (by decide) (by decide)⟩
    · refine ⟨fun ⟨ori, h⟩ => absurd h (parity_obstruct ori _ (by decide) (by decide)),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun ⟨ori, h⟩ => absurd h (valence_obstruct ori _ 6 (by decide) (by decide)),
        fun h => absurd h (by decide)⟩
    · refine ⟨fun ⟨ori, h⟩ => absurd h (valence_obstruct ori _ 5 (by decide) (by decide)),
        fun h => absurd h (by decide)⟩
  · intro E7 hadj _
    refine ⟨pathWeylWord [0, 1, 2, 3, 7], fun a b => path_ve _ _ _ ?_ rfl rfl a b⟩
    simp only [IsAdjPath, hadj]; decide
  · intro E8 hadj _ v
    fin_cases v
    · exact ⟨pathWeylWord [0], fun a b => path_ve [0] _ _ (by simp only [IsAdjPath]) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3, 4], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3, 4, 5], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3, 4, 5, 6], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3, 4, 5, 6, 7], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩
    · exact ⟨pathWeylWord [0, 1, 2, 3, 4, 5, 8], fun a b => path_ve _ _ _ (by simp only [IsAdjPath, hadj]; decide) rfl rfl a b⟩

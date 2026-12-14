import OMAStatements.S_mo_298291
import Mathlib.Tactic

namespace OMA.P_mo_298291
open OMA.S_mo_298291

/-! ### ITTM part -/

theorem det (M : ITTM) (init : Nat → Bool) : ∀ (α : WOrd) (cfg₁ cfg₂ : Config),
    RunsTo M init α cfg₁ → RunsTo M init α cfg₂ → cfg₁ = cfg₂ := by
  intro α cfg₁ cfg₂ h1
  induction h1 generalizing cfg₂ with
  | zero => intro h2; cases h2; rfl
  | succ h ih =>
    intro h2
    cases h2 with
    | succ h' => rw [ih _ h']
  | lim hs hst hh ht ih =>
    intro h2
    cases h2 with
    | @lim _ cs' _ hs' hst' hh' ht' =>
      have ecs : _ = cs' := funext fun n => ih n _ (hs' n)
      subst ecs
      rename_i cfg
      obtain ⟨s, h, t⟩ := cfg
      obtain ⟨s', h', t'⟩ := cfg₂
      simp only at hst hh ht hst' hh' ht'
      subst hst hh hst' hh'
      have et : t = t' := by
        funext c
        apply Bool.eq_iff_iff.2
        rw [ht c, ht' c]
      rw [et]

/-- scan right for a one, then walk left forever writing ones -/
def sigM : ITTM :=
  ⟨fun q b => if q = 0 then (3, b, Dir.right)
    else if q = 3 then (if b = true then (4, true, Dir.left) else (3, false, Dir.right))
    else (4, true, Dir.left)⟩

/-- finite-stage configurations -/
def run (init : Nat → Bool) (n : Nat) : Config := (step sigM)^[n] ⟨0, 0, init⟩

theorem run_succ (init : Nat → Bool) (n : Nat) : run init (n + 1) = step sigM (run init n) :=
  Function.iterate_succ_apply' _ _ _

theorem runsTo_fin (init : Nat → Bool) (n : Nat) : RunsTo sigM init (finOrd n) (run init n) := by
  induction n with
  | zero => exact RunsTo.zero
  | succ n ih => rw [run_succ]; exact RunsTo.succ ih

theorem limit_cfg (init : Nat → Bool) : ∃ cfg, RunsTo sigM init omegaOrd cfg ∧
    (cfg.tape 0 = true ↔ ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ (run init n).tape 0 = true) := by
  classical
  refine ⟨⟨2, 0, fun c => decide (∀ k : Nat, ∃ n : Nat, k ≤ n ∧ (run init n).tape c = true)⟩,
    ?_, by simp⟩
  exact RunsTo.lim (cs := run init) (runsTo_fin init) rfl rfl (fun c => by simp)

theorem step0 (init : Nat → Bool) : step sigM ⟨0, 0, init⟩ = ⟨3, 1, init⟩ := by
  have e : (fun c => if c = 0 then init 0 else init c) = init := by
    funext c; split <;> simp_all
  simp [step, sigM, e]

theorem step_scan (n : Nat) (tape : Nat → Bool) (h : tape n = false) :
    step sigM ⟨3, n, tape⟩ = ⟨3, n + 1, tape⟩ := by
  simp [step, sigM, h]
  funext c; by_cases hc : c = n <;> simp [hc, h]

theorem step_found (n : Nat) (tape : Nat → Bool) (h : tape n = true) :
    step sigM ⟨3, n, tape⟩ = ⟨4, n - 1, tape⟩ := by
  simp [step, sigM, h]
  funext c; by_cases hc : c = n <;> simp [hc, h]

theorem step_back (cfg : Config) (h : cfg.state = 4) :
    (step sigM cfg).state = 4 ∧ (step sigM cfg).head = cfg.head - 1 ∧
      (step sigM cfg).tape 0 = (if 0 = cfg.head then true else cfg.tape 0) := by
  obtain ⟨s, hd, t⟩ := cfg
  simp only at h
  subst h
  simp [step, sigM]

theorem run_false (init : Nat → Bool) (h : ∀ k, init (k + 1) = false) :
    ∀ n, run init (n + 1) = ⟨3, n + 1, init⟩ := by
  intro n
  induction n with
  | zero => rw [run_succ]; exact step0 init
  | succ n ih => rw [run_succ, ih]; exact step_scan _ _ (h n)

theorem run_scan (init : Nat → Bool) (k : Nat) (h : ∀ j, j < k → init (j + 1) = false) :
    ∀ n, n ≤ k → run init (n + 1) = ⟨3, n + 1, init⟩ := by
  intro n
  induction n with
  | zero => intro _; rw [run_succ]; exact step0 init
  | succ n ih =>
    intro hn
    rw [run_succ, ih (by omega)]; exact step_scan _ _ (h n (by omega))

theorem run_back (init : Nat → Bool) (k : Nat) (hk : init (k + 1) = true)
    (h : ∀ j, j < k → init (j + 1) = false) :
    ∀ j, (run init (k + 2 + j)).state = 4 ∧ (run init (k + 2 + j)).head = k - j ∧
      (k < j → (run init (k + 2 + j)).tape 0 = true) := by
  intro j
  induction j with
  | zero =>
    have e : run init (k + 2) = ⟨4, k, init⟩ := by
      rw [run_succ, run_scan init k h k le_rfl]; exact step_found _ _ hk
    rw [Nat.add_zero, e]
    exact ⟨rfl, rfl, fun hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨s, hd, t⟩ := ih
    obtain ⟨s', hd', t'⟩ := step_back _ s
    rw [show k + 2 + (j + 1) = k + 2 + j + 1 by omega, run_succ]
    refine ⟨s', by rw [hd', hd]; omega, fun hlt => ?_⟩
    rw [t', hd]
    have e : k - j = 0 := by omega
    simp [e]

theorem part2 : ∃ M : ITTM,
    (∀ init : Nat → Bool, init 0 = false → (∀ k : Nat, init (k + 1) = false) →
      ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = false) ∧
    (∀ init : Nat → Bool, init 0 = false → (∃ k : Nat, init (k + 1) = true) →
      ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = true) := by
  refine ⟨sigM, ?_, ?_⟩
  · intro init h0 hall
    obtain ⟨cfg, hr, ht⟩ := limit_cfg init
    refine ⟨cfg, hr, ?_⟩
    cases hc : cfg.tape 0 with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨n, hn, hv⟩ := ht.1 hc 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [run_false init hall m] at hv
      simp only at hv
      rw [h0] at hv
      exact Bool.noConfusion hv
  · intro init h0 hex
    classical
    obtain ⟨cfg, hr, ht⟩ := limit_cfg init
    refine ⟨cfg, hr, ht.2 (fun K => ?_)⟩
    have hk := Nat.find_spec hex
    have hmin : ∀ j, j < Nat.find hex → init (j + 1) = false := fun j hj => by
      have hj' := Nat.find_min hex hj
      simpa using hj'
    refine ⟨Nat.find hex + 2 + (Nat.find hex + 1 + K), by omega, ?_⟩
    exact (run_back init _ hk hmin _).2.2 (by omega)

/-! ### Church's thesis part -/

theorem part3 (φ : Nat → Nat → Option Nat) (hd : HasDiag φ) (hct : FormalCT φ) :
    ¬ ∃ h : Nat → Nat, ∀ e : Nat, (∃ y : Nat, φ e e = some y) ↔ h e = 0 := by
  rintro ⟨h, hh⟩
  obtain ⟨d, hdd⟩ := hd h (hct h)
  have h1 := hdd d
  by_cases h0 : h d = 0
  · rw [if_pos h0] at h1
    obtain ⟨y, hy⟩ := (hh d).2 h0
    rw [h1] at hy
    exact absurd hy (by simp)
  · rw [if_neg h0] at h1
    exact h0 ((hh d).1 ⟨0, h1⟩)

/-! ### Propositional part: Hilbert derivations with hypotheses -/

/-- derivability from a list of hypotheses; the flag switches double-negation elimination on -/
inductive Pr (c : Bool) : List IFormula → IFormula → Prop
  | hyp {Γ : List IFormula} {φ : IFormula} : φ ∈ Γ → Pr c Γ φ
  | ax {Γ : List IFormula} {φ : IFormula} : IProv φ → Pr c Γ φ
  | dne {Γ : List IFormula} (φ : IFormula) : c = true →
      Pr c Γ (.imp (.imp (.imp φ .bot) .bot) φ)
  | mp {Γ : List IFormula} {φ ψ : IFormula} : Pr c Γ (.imp φ ψ) → Pr c Γ φ → Pr c Γ ψ

theorem imp_self (φ : IFormula) : IProv (.imp φ φ) :=
  IProv.mp (IProv.mp (IProv.axS φ (.imp φ φ) φ) (IProv.axK φ (.imp φ φ))) (IProv.axK φ φ)

theorem ded {c : Bool} {Γ : List IFormula} {φ ψ : IFormula} (h : Pr c (φ :: Γ) ψ) :
    Pr c Γ (.imp φ ψ) := by
  generalize hΔ : φ :: Γ = Δ at h
  induction h with
  | hyp hm =>
    subst hΔ
    rcases List.mem_cons.1 hm with e | e
    · subst e; exact Pr.ax (imp_self _)
    · exact Pr.mp (Pr.ax (IProv.axK _ _)) (Pr.hyp e)
  | ax ha => exact Pr.mp (Pr.ax (IProv.axK _ _)) (Pr.ax ha)
  | dne χ hc => exact Pr.mp (Pr.ax (IProv.axK _ _)) (Pr.dne χ hc)
  | mp _ _ ih1 ih2 => exact Pr.mp (Pr.mp (Pr.ax (IProv.axS _ _ _)) ih1) ih2

theorem toI {φ : IFormula} (h : Pr false [] φ) : IProv φ := by
  generalize hΔ : ([] : List IFormula) = Δ at h
  generalize hc : false = c at h
  induction h with
  | hyp hm => subst hΔ; exact absurd hm (List.not_mem_nil)
  | ax ha => exact ha
  | dne χ hc' => subst hc; exact Bool.noConfusion hc'
  | mp _ _ ih1 ih2 => exact IProv.mp ih1 ih2

theorem toC {c : Bool} {φ : IFormula} (h : Pr c [] φ) : CProv φ := by
  generalize hΔ : ([] : List IFormula) = Δ at h
  induction h with
  | hyp hm => subst hΔ; exact absurd hm (List.not_mem_nil)
  | ax ha => exact CProv.ofIProv ha
  | dne χ hc' => exact CProv.axDNE χ
  | mp _ _ ih1 ih2 => exact CProv.mp ih1 ih2

section ND
variable {c : Bool} {Γ : List IFormula}

theorem andI {φ ψ : IFormula} (a : Pr c Γ φ) (b : Pr c Γ ψ) : Pr c Γ (.and φ ψ) :=
  Pr.mp (Pr.mp (Pr.ax (IProv.axAndI _ _)) a) b

theorem andL {φ ψ : IFormula} (a : Pr c Γ (.and φ ψ)) : Pr c Γ φ :=
  Pr.mp (Pr.ax (IProv.axAndEL _ _)) a

theorem andR {φ ψ : IFormula} (a : Pr c Γ (.and φ ψ)) : Pr c Γ ψ :=
  Pr.mp (Pr.ax (IProv.axAndER _ _)) a

theorem orL {φ ψ : IFormula} (a : Pr c Γ φ) : Pr c Γ (.or φ ψ) :=
  Pr.mp (Pr.ax (IProv.axOrIL _ _)) a

theorem orR {φ ψ : IFormula} (a : Pr c Γ ψ) : Pr c Γ (.or φ ψ) :=
  Pr.mp (Pr.ax (IProv.axOrIR _ _)) a

theorem orE {φ ψ χ : IFormula} (h : Pr c Γ (.or φ ψ)) (a : Pr c (φ :: Γ) χ)
    (b : Pr c (ψ :: Γ) χ) : Pr c Γ χ :=
  Pr.mp (Pr.mp (Pr.mp (Pr.ax (IProv.axOrE φ ψ χ)) (ded a)) (ded b)) h

theorem tneg (A : IFormula) :
    Pr c Γ (.imp (.imp (.imp (.imp A .bot) .bot) .bot) (.imp A .bot)) := by
  apply ded; apply ded
  refine Pr.mp (φ := .imp (.imp A .bot) .bot) (Pr.hyp (by simp)) ?_
  apply ded
  exact Pr.mp (φ := A) (Pr.hyp (by simp)) (Pr.hyp (by simp))

theorem stab (φ : IFormula) : ∀ Γ : List IFormula,
    Pr c Γ (.imp (.imp (.imp (dnTrans φ) .bot) .bot) (dnTrans φ)) := by
  induction φ with
  | atom p => intro Γ; exact tneg (.imp (.atom p) .bot)
  | bot =>
    intro Γ
    apply ded
    refine Pr.mp (φ := .imp .bot .bot) (Pr.hyp (by simp [dnTrans])) ?_
    apply ded; exact Pr.hyp (by simp)
  | imp A B ihA ihB =>
    intro Γ
    apply ded
    show Pr c _ (.imp (dnTrans A) (dnTrans B))
    apply ded
    refine Pr.mp (φ := .imp (.imp (dnTrans B) .bot) .bot) (ihB _) ?_
    apply ded
    refine Pr.mp (φ := .imp (.imp (dnTrans A) (dnTrans B)) .bot) (Pr.hyp (by simp [dnTrans])) ?_
    apply ded
    refine Pr.mp (φ := dnTrans B) (Pr.hyp (by simp)) ?_
    exact Pr.mp (φ := dnTrans A) (Pr.hyp (by simp)) (Pr.hyp (by simp))
  | and A B ihA ihB =>
    intro Γ
    apply ded
    show Pr c _ (.and (dnTrans A) (dnTrans B))
    refine andI ?_ ?_
    · refine Pr.mp (φ := .imp (.imp (dnTrans A) .bot) .bot) (ihA _) ?_
      apply ded
      refine Pr.mp (φ := .imp (.and (dnTrans A) (dnTrans B)) .bot)
        (Pr.hyp (by simp [dnTrans])) ?_
      apply ded
      refine Pr.mp (φ := dnTrans A) (Pr.hyp (by simp)) ?_
      exact andL (ψ := dnTrans B) (Pr.hyp (by simp))
    · refine Pr.mp (φ := .imp (.imp (dnTrans B) .bot) .bot) (ihB _) ?_
      apply ded
      refine Pr.mp (φ := .imp (.and (dnTrans A) (dnTrans B)) .bot)
        (Pr.hyp (by simp [dnTrans])) ?_
      apply ded
      refine Pr.mp (φ := dnTrans B) (Pr.hyp (by simp)) ?_
      exact andR (φ := dnTrans A) (Pr.hyp (by simp))
  | or A B _ _ =>
    intro Γ
    exact tneg (.and (.imp (dnTrans A) .bot) (.imp (dnTrans B) .bot))

end ND

theorem itrans {φ : IFormula} (h : IProv φ) : IProv (dnTrans φ) := by
  induction h with
  | axK φ ψ => exact IProv.axK _ _
  | axS φ ψ χ => exact IProv.axS _ _ _
  | axEFQ φ => exact IProv.axEFQ _
  | axAndI φ ψ => exact IProv.axAndI _ _
  | axAndEL φ ψ => exact IProv.axAndEL _ _
  | axAndER φ ψ => exact IProv.axAndER _ _
  | axOrIL φ ψ =>
    apply toI
    show Pr false [] (.imp (dnTrans φ)
      (.imp (.and (.imp (dnTrans φ) .bot) (.imp (dnTrans ψ) .bot)) .bot))
    apply ded; apply ded
    refine Pr.mp (φ := dnTrans φ) ?_ (Pr.hyp (by simp))
    exact andL (ψ := .imp (dnTrans ψ) .bot) (Pr.hyp (by simp))
  | axOrIR φ ψ =>
    apply toI
    show Pr false [] (.imp (dnTrans ψ)
      (.imp (.and (.imp (dnTrans φ) .bot) (.imp (dnTrans ψ) .bot)) .bot))
    apply ded; apply ded
    refine Pr.mp (φ := dnTrans ψ) ?_ (Pr.hyp (by simp))
    exact andR (φ := .imp (dnTrans φ) .bot) (Pr.hyp (by simp))
  | axOrE φ ψ χ =>
    apply toI
    show Pr false [] (.imp (.imp (dnTrans φ) (dnTrans χ)) (.imp (.imp (dnTrans ψ) (dnTrans χ))
      (.imp (.imp (.and (.imp (dnTrans φ) .bot) (.imp (dnTrans ψ) .bot)) .bot) (dnTrans χ))))
    apply ded; apply ded; apply ded
    refine Pr.mp (φ := .imp (.imp (dnTrans χ) .bot) .bot) (stab χ _) ?_
    apply ded
    refine Pr.mp (φ := .and (.imp (dnTrans φ) .bot) (.imp (dnTrans ψ) .bot))
      (Pr.hyp (by simp)) ?_
    refine andI ?_ ?_
    · apply ded
      refine Pr.mp (φ := dnTrans χ) (Pr.hyp (by simp)) ?_
      exact Pr.mp (φ := dnTrans φ) (Pr.hyp (by simp)) (Pr.hyp (by simp))
    · apply ded
      refine Pr.mp (φ := dnTrans χ) (Pr.hyp (by simp)) ?_
      exact Pr.mp (φ := dnTrans ψ) (Pr.hyp (by simp)) (Pr.hyp (by simp))
  | mp _ _ ih1 ih2 => exact IProv.mp ih1 ih2

theorem ctrans {φ : IFormula} (h : CProv φ) : IProv (dnTrans φ) := by
  induction h with
  | ofIProv h => exact itrans h
  | axDNE φ => exact toI (stab φ [])
  | mp _ _ ih1 ih2 => exact IProv.mp ih1 ih2

theorem cequiv (φ : IFormula) : ∀ Γ : List IFormula,
    Pr true Γ (.imp φ (dnTrans φ)) ∧ Pr true Γ (.imp (dnTrans φ) φ) := by
  induction φ with
  | atom p =>
    intro Γ
    refine ⟨?_, Pr.dne (.atom p) rfl⟩
    show Pr true Γ (.imp (.atom p) (.imp (.imp (.atom p) .bot) .bot))
    apply ded; apply ded
    exact Pr.mp (φ := .atom p) (Pr.hyp (by simp)) (Pr.hyp (by simp))
  | bot =>
    intro Γ
    exact ⟨Pr.ax (imp_self _), Pr.ax (imp_self _)⟩
  | imp A B ihA ihB =>
    intro Γ
    constructor
    · show Pr true Γ (.imp (.imp A B) (.imp (dnTrans A) (dnTrans B)))
      apply ded; apply ded
      refine Pr.mp (φ := B) (ihB _).1 ?_
      refine Pr.mp (φ := A) (Pr.hyp (by simp)) ?_
      exact Pr.mp (φ := dnTrans A) (ihA _).2 (Pr.hyp (by simp))
    · show Pr true Γ (.imp (.imp (dnTrans A) (dnTrans B)) (.imp A B))
      apply ded; apply ded
      refine Pr.mp (φ := dnTrans B) (ihB _).2 ?_
      refine Pr.mp (φ := dnTrans A) (Pr.hyp (by simp)) ?_
      exact Pr.mp (φ := A) (ihA _).1 (Pr.hyp (by simp))
  | and A B ihA ihB =>
    intro Γ
    constructor
    · show Pr true Γ (.imp (.and A B) (.and (dnTrans A) (dnTrans B)))
      apply ded
      refine andI ?_ ?_
      · exact Pr.mp (φ := A) (ihA _).1 (andL (ψ := B) (Pr.hyp (by simp)))
      · exact Pr.mp (φ := B) (ihB _).1 (andR (φ := A) (Pr.hyp (by simp)))
    · show Pr true Γ (.imp (.and (dnTrans A) (dnTrans B)) (.and A B))
      apply ded
      refine andI ?_ ?_
      · exact Pr.mp (φ := dnTrans A) (ihA _).2 (andL (ψ := dnTrans B) (Pr.hyp (by simp)))
      · exact Pr.mp (φ := dnTrans B) (ihB _).2 (andR (φ := dnTrans A) (Pr.hyp (by simp)))
  | or A B ihA ihB =>
    intro Γ
    constructor
    · show Pr true Γ (.imp (.or A B)
        (.imp (.and (.imp (dnTrans A) .bot) (.imp (dnTrans B) .bot)) .bot))
      apply ded; apply ded
      refine orE (φ := A) (ψ := B) (Pr.hyp (by simp)) ?_ ?_
      · refine Pr.mp (φ := dnTrans A) ?_ ?_
        · exact andL (ψ := .imp (dnTrans B) .bot) (Pr.hyp (by simp))
        · exact Pr.mp (φ := A) (ihA _).1 (Pr.hyp (by simp))
      · refine Pr.mp (φ := dnTrans B) ?_ ?_
        · exact andR (φ := .imp (dnTrans A) .bot) (Pr.hyp (by simp))
        · exact Pr.mp (φ := B) (ihB _).1 (Pr.hyp (by simp))
    · show Pr true Γ (.imp (.imp (.and (.imp (dnTrans A) .bot) (.imp (dnTrans B) .bot)) .bot)
        (.or A B))
      apply ded
      refine Pr.mp (φ := .imp (.imp (.or A B) .bot) .bot) (Pr.dne (.or A B) rfl) ?_
      apply ded
      refine Pr.mp (φ := .and (.imp (dnTrans A) .bot) (.imp (dnTrans B) .bot))
        (Pr.hyp (by simp)) ?_
      refine andI ?_ ?_
      · apply ded
        refine Pr.mp (φ := .or A B) (Pr.hyp (by simp)) ?_
        exact orL (ψ := B) (Pr.mp (φ := dnTrans A) (ihA _).2 (Pr.hyp (by simp)))
      · apply ded
        refine Pr.mp (φ := .or A B) (Pr.hyp (by simp)) ?_
        exact orR (φ := A) (Pr.mp (φ := dnTrans B) (ihB _).2 (Pr.hyp (by simp)))

theorem lem_nn (φ : IFormula) : IProv (ineg (ineg (.or φ (ineg φ)))) := by
  apply toI
  show Pr false [] (.imp (.imp (.or φ (.imp φ .bot)) .bot) .bot)
  apply ded
  refine Pr.mp (φ := .or φ (.imp φ .bot)) (Pr.hyp (by simp)) ?_
  refine orR (φ := φ) ?_
  apply ded
  refine Pr.mp (φ := .or φ (.imp φ .bot)) (Pr.hyp (by simp)) ?_
  exact orL (ψ := .imp φ .bot) (Pr.hyp (by simp))

end OMA.P_mo_298291

open OMA.S_mo_298291 OMA.P_mo_298291 in
/-- Determinism by induction on runs; a scan-then-walk-left machine for the Sigma-1 test; diagonal argument; double-negation translation via a deduction theorem for Hilbert derivations with hypotheses. -/
theorem OMA.solution : type_of% @OMA.S_mo_298291.main := by
  refine ⟨fun M init => det M init, part2, part3,
    fun φ => ⟨toC (cequiv φ []).1, toC (cequiv φ []).2⟩,
    fun φ => ⟨ctrans, fun h => CProv.mp (toC (cequiv φ []).2) (CProv.ofIProv h)⟩, lem_nn⟩

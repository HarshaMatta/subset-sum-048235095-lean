import Submission.Fast.Liu5.DrawTrial
import Submission.Fast.Assembly.Body
import Submission.Fast.Harmonic.Score

/-!
# Liu §5 Master Error Bound & Ring-Generic Checksum Verdict (`LM08-R3`)

Modular assembly of the four pure-math error bounds for the Liu §5 oriented-join stage:
1. `l5BadPrime_R3_le`: probability `P` fails `GoodPrime` is `≤ U_badP_R3 n`.
2. `l5Miss_R3_le`: under `GoodPrime P`, union bound of uncapped alias-class miss is `≤ U_miss_R3 n`.
3. `l5Retained_R3_le`: for every `P ∈ primeSet`, `E[retained] / cap ≤ U_ret_R3 n`.
4. `l5Pairs_R3_le`: averaged over `P ∈ primeSet`, `E[colliding nonzero pairs] / cap ≤ U_pair_R3 n`.

Combined into `l5Stage_err_R3` (`≤ UES_R3 n`), together with the carry-free checksum verdict
`l5Verdict_sound` and single-target error composition `l5TargetRun_err`.
-/

open Finset Real Filter SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Checksum SS.Fast.Det SS.Fast.Numbers SS.Fast.Harmonic

namespace SS.Fast.Liu5

/-- Opaque hit predicate so `Classical.propDecidable` never collides with computable `Finset.mem`
on `l5TrialFound`. -/
private irreducible_def clHitPred (cfg : Liu5Cfg) {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n)
    (m r : ℕ) (cl : AliasCl n) (k : ℕ) (od : Option (Finset ℕ × ℕ × ℕ)) : Prop :=
  match od with
  | none => False
  | some (S, a0, s0) =>
    cl ∈ l5TrialFound cfg w P t bp m k (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)

/-! ## 1. Schedule, cost model, evaluator contract, and `seqL` helpers -/

/-- Active layers for `mBlockR4` given `NM = |Σ(M)|`: all `k ≤ m` with `NM ≤ (m + 1) * C(m, k)`. -/
def l5ActiveLayersR3 (n NM : ℕ) : List ℕ :=
  let m := mBlockR4 n
  (List.range (m + 1)).filter fun k => decide (NM ≤ (m + 1) * m.choose k)

/-- Trial schedule: each active layer `k` repeated `trialsLayer n m k NM` times. -/
def l5ScheduleR3 (n NM : ℕ) : List ℕ :=
  let m := mBlockR4 n
  (l5ActiveLayersR3 n NM).flatMap fun k => List.replicate (trialsLayer n m k NM) k

/-- Uncapped cost of one trial outcome `(k, od)` (sum of left retained, right retained, and
colliding nonzero-discrepancy pairs). -/
def l5TrialCost (cfg : Liu5Cfg) {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m r : ℕ)
    (k : ℕ) (od : Option (Finset ℕ × ℕ × ℕ)) : ℕ :=
  match od with
  | none => 0
  | some (S, a0, s0) =>
    let M₁ := shiftSub n m r S
    let a : ZMod P := ((a0 + 1 : ℕ) : ZMod P)
    let s : ZMod P := (s0 : ZMod P)
    (l5RetLeft cfg w P bp m k M₁ a s).card +
      (l5RetRight cfg w P t bp m k M₁ a s).card +
      (l5CollPairs cfg w P t bp m k M₁ a s).card

/-- Uncapped total cost across a list of drawn trials `ds`. -/
def l5TotalCost (cfg : Liu5Cfg) {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m r : ℕ)
    (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) : ℕ :=
  (ds.map fun p => l5TrialCost cfg w P t bp m r p.1 p.2).sum

/-- Contract satisfied by the online-capped Word-RAM Liu §5 stage evaluator `eval`:
1. Soundness: every emitted class is a genuine alias class.
2. Uncapped completeness: whenever `l5TotalCost ≤ cap`, every class found by any drawn trial is emitted. -/
def L5EvalSpec (cfg : Liu5Cfg) {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m r cap : ℕ)
    (eval : List (ℕ × Option (Finset ℕ × ℕ × ℕ)) → Finset (AliasCl n)) : Prop :=
  (∀ ds, eval ds ⊆ aliasClasses w P t bp) ∧
  (∀ ds, l5TotalCost cfg w P t bp m r ds ≤ cap →
    ∀ p ∈ ds, ∀ S a0 s0, p.2 = some (S, a0, s0) →
      l5TrialFound cfg w P t bp m p.1 (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) ⊆ eval ds)

/-- The concrete Liu §5 probabilistic stage program for one target `t` (zero carry loop). -/
def l5StageProg (cfg : Liu5Cfg) {w n : ℕ} (P m Ka : ℕ) (sched : List ℕ)
    (eval : List (ℕ × Option (Finset ℕ × ℕ × ℕ)) → Finset (AliasCl n)) :
    Prog (BitVec w) (Finset (AliasCl n)) :=
  Prog.bind (seqL sched fun k => l5DrawTrial P m (m1Layer cfg m k) Ka) fun ds => ret (eval ds)

private theorem E_seqL_sum {w : ℕ} {ι α : Type} (L : List ι) (p : ι → Prog (BitVec w) α)
    (cost : ι → α → ℝ) :
    E (seqL L p) (fun ds => (ds.map fun x => cost x.1 x.2).sum) =
      (L.map fun i => E (p i) (cost i)).sum := by
  induction L with
  | nil => change E (ret []) _ = _; rw [E_ret]; rfl
  | cons i L ih =>
    change E (Prog.bind (p i) fun a => Prog.bind (seqL (w := w) L p) fun ds => ret ((i, a) :: ds))
      (fun ds => (ds.map fun x => cost x.1 x.2).sum) = _
    rw [E_bind, List.map_cons, List.sum_cons]
    have hstep : ∀ a, E (Prog.bind (seqL (w := w) L p) fun ds => ret ((i, a) :: ds))
        (fun ds => (ds.map fun x => cost x.1 x.2).sum) =
        cost i a + (L.map fun j => E (p j) (cost j)).sum := by
      intro a; rw [E_bind]; simp only [E_ret, List.map_cons, List.sum_cons]; rw [E_add, E_const, ih]
    simp_rw [hstep]; rw [E_add, E_const]

open Classical in
private theorem E_seqL_all_miss {w : ℕ} {ι α : Type} [DecidableEq ι] (L : List ι)
    (p : ι → Prog (BitVec w) α) (k : ι) (hit : α → Prop)
    {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hmiss : E (p k) (fun a => if hit a then (0 : ℝ) else 1) ≤ q) :
    E (seqL L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) ≤
      q ^ (L.count k) := by
  induction L with
  | nil =>
    change E (ret []) _ ≤ _
    rw [E_ret, List.count_nil, pow_zero]
    split_ifs <;> norm_num
  | cons i L ih =>
    change E (Prog.bind (p i) fun a => Prog.bind (seqL (w := w) L p) fun ds => ret ((i, a) :: ds))
      (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) ≤ _
    rw [E_bind]
    have hstep : ∀ a,
        E (Prog.bind (seqL (w := w) L p) fun ds => ret ((i, a) :: ds))
          (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) =
        (if i = k ∧ hit a then (0 : ℝ) else 1) *
          E (seqL (w := w) L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) := by
      intro a; rw [E_bind]; simp only [E_ret]
      by_cases hih : i = k ∧ hit a
      · rw [if_pos hih, zero_mul]
        trans E (seqL (w := w) L p) (fun _ => 0)
        · congr 1; funext ds
          have hne : ¬ (∀ x ∈ (i, a) :: ds, x.1 = k → ¬ hit x.2) :=
            fun h => h (i, a) List.mem_cons_self hih.1 hih.2
          rw [if_neg hne]
        · exact E_const _ 0
      · rw [if_neg hih, one_mul]
        congr 1; funext ds
        have hiff : (∀ x ∈ (i, a) :: ds, x.1 = k → ¬ hit x.2) ↔ (∀ x ∈ ds, x.1 = k → ¬ hit x.2) := by
          constructor
          · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
          · intro h x hx hxk
            rcases List.mem_cons.mp hx with rfl | hmem
            · intro hha; exact hih ⟨hxk, hha⟩
            · exact h x hmem hxk
        simp only [hiff]
    simp_rw [hstep]
    have hmul : E (p i) (fun a => (if i = k ∧ hit a then (0 : ℝ) else 1) *
        E (seqL (w := w) L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0)) =
        E (p i) (fun a => if i = k ∧ hit a then (0 : ℝ) else 1) *
        E (seqL (w := w) L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) := by
      have hcomm : (fun a => (if i = k ∧ hit a then (0 : ℝ) else 1) *
          E (seqL (w := w) L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0)) =
          (fun a => E (seqL (w := w) L p) (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ hit x.2 then (1 : ℝ) else 0) *
          (if i = k ∧ hit a then (0 : ℝ) else 1)) := by funext a; ring
      rw [hcomm, E_smul, mul_comm]
    rw [hmul]
    by_cases hik : i = k
    · subst hik; rw [List.count_cons_self, pow_succ']
      have heq : E (p i) (fun a => if i = i ∧ hit a then (0 : ℝ) else 1) =
          E (p i) (fun a => if hit a then (0 : ℝ) else 1) := by
        congr 1; funext a; simp
      rw [heq]
      exact mul_le_mul hmiss ih (E_nonneg _ fun _ => by split_ifs <;> norm_num) hq0
    · rw [List.count_cons_of_ne hik]
      have heq : E (p i) (fun a => if i = k ∧ hit a then (0 : ℝ) else 1) = 1 := by
        trans E (p i) (fun _ => 1)
        · congr 1; funext a; simp [hik]
        · exact E_const _ 1
      rw [heq, one_mul]; exact ih

private theorem sum_flatMap_replicate (L : List ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ) :
    ((L.flatMap fun k => List.replicate (g k) k).map f).sum =
      (L.map fun k => (g k : ℝ) * f k).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons, ih]

private theorem hL0_denom_R3 {n : ℕ} (hn : 100000 ≤ n) :
    (2 : ℝ) ^ ((523223092 / 1000000000 : ℝ) * (n : ℝ) - 1) ≤ ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)) := by
  have hL0_ge : 2 ≤ Liu5.L0R3 n := by unfold Liu5.L0R3; omega
  have hL0_gt : (523223092 / 1000000000 : ℝ) * (n : ℝ) ≤ (Liu5.L0R3 n : ℝ) := by
    unfold Liu5.L0R3
    have hlt := Nat.lt_div_mul_add (a := 523223092 * n) (show 0 < 1000000000 by norm_num)
    have hR : ((523223092 * n : ℕ) : ℝ) < ((523223092 * n / 1000000000 : ℕ) : ℝ) * 1000000000 + 1000000000 := by exact_mod_cast hlt
    push_cast at hR ⊢; linarith
  have hL0_big : (2 : ℝ) ≤ Liu5.L0R3 n := by exact_mod_cast hL0_ge
  have h2L0_ge : (4 : ℝ) ≤ (2 : ℝ) ^ Liu5.L0R3 n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ Liu5.L0R3 n := pow_le_pow_right₀ (by norm_num) hL0_ge
  calc (2 : ℝ) ^ ((523223092 / 1000000000 : ℝ) * (n : ℝ) - 1)
      = (2 : ℝ) ^ ((523223092 / 1000000000 : ℝ) * (n : ℝ)) / 2 := by rw [rpow_sub (by norm_num), rpow_one]
    _ ≤ (2 : ℝ) ^ (Liu5.L0R3 n : ℝ) / 2 := div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hL0_gt) (by norm_num)
    _ = (2 : ℝ) ^ Liu5.L0R3 n / 2 := by rw [rpow_natCast]
    _ ≤ (Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2) := by nlinarith

private theorem hfracB_R3 {n B : ℕ} (hn : 100000 ≤ n) (hBmax : (B : ℝ) ≤ BmaxR3 n) :
    (B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)) ≤
      BmaxR3 n * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ)) := by
  have h1 : (B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)) ≤
      BmaxR3 n / (2 : ℝ) ^ ((523223092 / 1000000000 : ℝ) * (n : ℝ) - 1) :=
    div_le_div₀ (by unfold BmaxR3; positivity) hBmax (by positivity) (hL0_denom_R3 hn)
  refine h1.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← rpow_neg (by norm_num),
      show -((523223092 / 1000000000 : ℝ) * (n : ℝ) - 1) = (1 : ℝ) + -(523223092 / 1000000000 : ℝ) * (n : ℝ) by ring,
      rpow_add (by norm_num), mul_assoc]

private theorem hcap_ge_R3 (n : ℕ) : (2 : ℝ) ^ ((482350889 / 1000000000 : ℝ) * (n : ℝ)) ≤ (capR3 n : ℝ) := by
  unfold capR3; push_cast; rw [← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hlt := Nat.lt_div_mul_add (a := 482350889 * n) (show 0 < 1000000000 by norm_num)
  have hR : ((482350889 * n : ℕ) : ℝ) < ((482350889 * n / 1000000000 : ℕ) : ℝ) * 1000000000 + 1000000000 := by exact_mod_cast hlt
  push_cast at hR ⊢; linarith

private theorem hR_le_R3 {n NM k : ℕ} (hn : 100000 ≤ n) (hk : k ∈ l5ActiveLayersR3 n NM) :
    (trialsLayer n (mBlockR4 n) k NM : ℝ) ≤
      65 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((mBlockR4 n).choose k : ℝ) / (NM : ℝ) := by
  let m := mBlockR4 n
  have hm_eq : m = n / 3 := rfl
  simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
  change k < m + 1 ∧ NM ≤ (m + 1) * m.choose k at hk
  unfold trialsLayer
  have hdiv := Nat.cast_div_le (α := ℝ) (m := 64 * (n + 1) ^ 2 * m.choose k + NM - 1) (n := NM)
  have hmn : m + 1 ≤ (n + 1) ^ 2 := by nlinarith [show m ≤ n by omega]
  have h2 : NM ≤ (n + 1) ^ 2 * m.choose k := hk.2.trans (Nat.mul_le_mul_right _ hmn)
  have hsum : 64 * (n + 1) ^ 2 * m.choose k + (n + 1) ^ 2 * m.choose k = 65 * (n + 1) ^ 2 * m.choose k := by ring
  have h3 : 64 * (n + 1) ^ 2 * m.choose k + NM - 1 ≤ 65 * (n + 1) ^ 2 * m.choose k := by omega
  have h3R : ((64 * (n + 1) ^ 2 * m.choose k + NM - 1 : ℕ) : ℝ) ≤
      65 * ((n + 1 : ℕ) : ℝ) ^ 2 * (m.choose k : ℝ) := by exact_mod_cast h3
  exact hdiv.trans (div_le_div_of_nonneg_right h3R (Nat.cast_nonneg _))

private theorem hRecCards_R3 (cfg : Liu5Cfg) {n k : ℕ} (hn : 100000 ≤ n) (wt : Fin n → ℤ)
    (M₁ : Finset (Fin n)) (hM₁ : M₁ ∈ (bpOf n (mBlockR4 n) wt).M.powersetCard (m1Layer cfg (mBlockR4 n) k)) :
    let m := mBlockR4 n
    let bp := bpOf n m wt
    let NM := (sumSet wt bp.M).card
    let m₁ := m1Layer cfg m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfg m k
    let j₂ := j2Layer cfg m k
    let e₁ := e1Layer cfg n m k
    let e₂ := (n - 3 * m) - e₁
    (l5LeftRecs cfg wt bp m k M₁).card ≤ NM * 2 ^ (e₁ + m₁ + j₂) * m₂.choose j₂ ∧
    (l5RightRecs cfg wt bp m k M₁).card ≤ NM * 2 ^ (e₂ + m₂ + j₁) * m₁.choose j₁ := by
  intro m bp NM m₁ m₂ j₁ j₂ e₁ e₂
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hbp := bpOf_props hm3 wt
  obtain ⟨hM₁sub, hM₁card⟩ := mem_powersetCard.mp hM₁
  have hM₂card : (bp.M \ M₁).card = m₂ := by rw [card_sdiff_of_subset hM₁sub, hbp.2.2.1, hM₁card]
  have he1_le : e₁ ≤ n - 3 * m := by unfold e₁ e1Layer; exact Nat.zero_le _
  have he1_bd : 3 * m + e₁ ≤ n := by omega
  constructor
  · simp only [l5LeftRecs, card_product, card_powerset, card_signedVecs, hM₁card, hM₂card]
    rw [show e1Layer cfg n m k = e₁ from rfl, card_blockE1 he1_bd]
    change (sumSet wt bp.A).card * (2 ^ e₁ * (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂))) ≤ _
    have hA_le : (sumSet wt bp.A).card ≤ NM := hbp.2.2.2.2.1
    calc (sumSet wt bp.A).card * (2 ^ e₁ * (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂)))
        ≤ NM * (2 ^ e₁ * (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂))) := Nat.mul_le_mul_right _ hA_le
      _ = NM * 2 ^ (e₁ + m₁ + j₂) * m₂.choose j₂ := by rw [pow_add, pow_add]; ring
  · simp only [l5RightRecs, card_product, card_powerset, card_signedVecs, hM₁card, hM₂card]
    rw [show e1Layer cfg n m k = e₁ from rfl, card_blockE2 he1_bd]
    change (sumSet wt bp.B).card * (2 ^ e₂ * (2 ^ m₂ * (m₁.choose j₁ * 2 ^ j₁))) ≤ _
    have hB_le : (sumSet wt bp.B).card ≤ NM := hbp.2.2.2.2.2.1
    calc (sumSet wt bp.B).card * (2 ^ e₂ * (2 ^ m₂ * (m₁.choose j₁ * 2 ^ j₁)))
        ≤ NM * (2 ^ e₂ * (2 ^ m₂ * (m₁.choose j₁ * 2 ^ j₁))) := Nat.mul_le_mul_right _ hB_le
      _ = NM * 2 ^ (e₂ + m₂ + j₁) * m₁.choose j₁ := by rw [pow_add, pow_add]; ring

/-! ## 2. Four modular error lemmas (`BadPrime`, `Miss`, `Retained`, `Pairs`) -/

private theorem choose_mono_half {m d s : ℕ} (hds : d ≤ s) (hs : 2 * s ≤ m) :
    m.choose d ≤ m.choose s := by
  induction s, hds using Nat.le_induction with
  | base => exact le_rfl
  | succ k hdk ih =>
    have hstep : m.choose k ≤ m.choose (k + 1) := by
      have heq := Nat.choose_succ_right_eq m k
      have hle : k + 1 ≤ m - k := by omega
      nlinarith
    exact (ih (by omega)).trans hstep

/-- Term 1: Prime-averaged probability that `P` fails `GoodPrime` is at most `U_badP_R3 n`. -/
theorem l5BadPrime_R3_le {n : ℕ} (hn : 100000 ≤ n) (k0 B : ℕ)
    (hk0 : 2 * (Liu5.L0R3 n + k0) ≤ 2 ^ k0) (hBmax : (B : ℝ) ≤ BmaxR3 n)
    (wt : Fin n → ℤ) (t : ℤ) (hBt : 2 * (∑ i : Fin n, |wt i|) + |t| < (2 : ℤ) ^ B) :
    let m := mBlockR4 n
    let bp := bpOf n m wt
    avg (primeSet (Liu5.L0R3 n) k0) (fun P => if GoodPrime wt bp.M (sR4 m) P then (0 : ℝ) else 1) ≤
      U_badP_R3 n := by
  intro m bp
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hL0_ge : 2 ≤ Liu5.L0R3 n := by unfold Liu5.L0R3; omega
  have hbp := bpOf_props hm3 wt
  have hsum_abs : ∑ i ∈ bp.M, |wt i| < (2 : ℤ) ^ B := by
    have h1 : ∑ i ∈ bp.M, |wt i| ≤ ∑ i : Fin n, |wt i| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i : Fin n, |wt i| := sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ |t| := abs_nonneg t
    linarith
  have hB_diff : ∀ ab ∈ diffPats bp.M (sR4 m), (diffVal wt ab).natAbs < 2 ^ B := by
    intro ab hab
    simp only [diffPats, mem_biUnion, mem_filter, mem_powerset, mem_image] at hab
    obtain ⟨D, ⟨hDM, _⟩, A, hAD, rfl⟩ := hab
    have habs : |diffVal wt (A, D \ A)| ≤ ∑ i ∈ bp.M, |wt i| := by
      unfold diffVal
      have h1 : |∑ i ∈ A, wt i| ≤ ∑ i ∈ A, |wt i| := abs_sum_le_sum_abs _ _
      have h2 : |∑ i ∈ D \ A, wt i| ≤ ∑ i ∈ D \ A, |wt i| := abs_sum_le_sum_abs _ _
      have hu : (∑ i ∈ A, |wt i|) + (∑ i ∈ D \ A, |wt i|) = ∑ i ∈ D, |wt i| := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hAD]
      have hle : ∑ i ∈ D, |wt i| ≤ ∑ i ∈ bp.M, |wt i| :=
        sum_le_sum_of_subset_of_nonneg hDM fun _ _ _ => abs_nonneg _
      have htr := abs_sub (∑ i ∈ A, wt i) (∑ i ∈ D \ A, wt i)
      linarith
    have hlt : ((diffVal wt (A, D \ A)).natAbs : ℤ) < (2 : ℤ) ^ B := by
      rw [Int.natCast_natAbs]; exact lt_of_le_of_lt habs hsum_abs
    exact_mod_cast hlt
  have hbad := badPrime_prob_le (Liu5.L0R3 n) k0 B hL0_ge hk0 wt bp.M (sR4 m) hB_diff
  rw [hbp.2.2.1] at hbad
  have hs2 : 2 * sR4 m ≤ m := by unfold sR4; omega
  have hsum_le : ∑ d ∈ range (sR4 m + 1), m.choose d * 2 ^ d ≤ (sR4 m + 1) * (m.choose (sR4 m) * 2 ^ (sR4 m)) := by
    calc ∑ d ∈ range (sR4 m + 1), m.choose d * 2 ^ d
        ≤ ∑ _d ∈ range (sR4 m + 1), (m.choose (sR4 m) * 2 ^ (sR4 m)) := by
          refine sum_le_sum fun d hd => ?_
          have hds : d ≤ sR4 m := by have := mem_range.mp hd; omega
          exact Nat.mul_le_mul (choose_mono_half hds hs2) (Nat.pow_le_pow_right (by norm_num) hds)
      _ = (sR4 m + 1) * (m.choose (sR4 m) * 2 ^ (sR4 m)) := by rw [sum_const, card_range, smul_eq_mul]
  have hsum_leR : ((∑ d ∈ range (sR4 m + 1), m.choose d * 2 ^ d : ℕ) : ℝ) ≤
      ((sR4 m + 1 : ℕ) : ℝ) * (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m) := by
    have h1 : ((∑ d ∈ range (sR4 m + 1), m.choose d * 2 ^ d : ℕ) : ℝ) ≤
        (((sR4 m + 1) * (m.choose (sR4 m) * 2 ^ (sR4 m)) : ℕ) : ℝ) := by exact_mod_cast hsum_le
    refine h1.trans (le_of_eq ?_); push_cast; ring
  have hbad2 : avg (primeSet (Liu5.L0R3 n) k0) (fun P => if GoodPrime wt bp.M (sR4 m) P then (0 : ℝ) else 1) ≤
      ((sR4 m + 1 : ℕ) : ℝ) * (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m) *
        ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))) := by
    refine hbad.trans (mul_le_mul_of_nonneg_right hsum_leR ?_)
    exact div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le (by positivity) (hL0_denom_R3 hn)).le
  refine hbad2.trans ?_
  have hs_le_m : sR4 m ≤ m := by omega
  have hpow_comb : ((sR4 m + 1 : ℕ) : ℝ) * (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m) ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) := by
    have hs1 : ((sR4 m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show sR4 m + 1 ≤ n + 1 by omega)
    have hprod : (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m) ≤
        (2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) := by
      have h1 := choose_le_inv_binom m (sR4 m) hs_le_m (p := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
      have hcs : (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m) ≤ (5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (sR4 m) := by
        have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ (sR4 m) * (1 - 1 / 5 : ℝ) ^ (m - sR4 m) := by positivity
        have hmul : (m.choose (sR4 m) : ℝ) ≤ (5 : ℝ) ^ (sR4 m) * (5 / 4 : ℝ) ^ (m - sR4 m) := by
          calc (m.choose (sR4 m) : ℝ) ≤ 1 / ((1 / 5 : ℝ) ^ (sR4 m) * (1 - 1 / 5 : ℝ) ^ (m - sR4 m)) := (le_div_iff₀ hpos).mpr (by linarith only [h1])
            _ = (5 : ℝ) ^ (sR4 m) * (5 / 4 : ℝ) ^ (m - sR4 m) := by
              rw [show (1 - 1 / 5 : ℝ) = (4 / 5 : ℝ) by norm_num, one_div_pow,
                show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, inv_pow, one_div, one_div, mul_inv, inv_inv, inv_inv]
        calc (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m)
            ≤ ((5 : ℝ) ^ (sR4 m) * (5 / 4 : ℝ) ^ (m - sR4 m)) * (2 : ℝ) ^ (sR4 m) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (5 / 4 : ℝ) ^ (m - sR4 m) * ((5 / 4 : ℝ) * 8) ^ (sR4 m) := by
              rw [show ((5 / 4 : ℝ) * 8) = 10 by norm_num,
                show (10 : ℝ) ^ (sR4 m) = (5 : ℝ) ^ (sR4 m) * (2 : ℝ) ^ (sR4 m) by rw [← mul_pow]; norm_num]; ring
          _ = (5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (sR4 m) := by
              rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hs_le_m]
      have hs_ub : sR4 m ≤ m / 5 + 8 := by unfold sR4; omega
      have h8s : (8 : ℝ) ^ (sR4 m) ≤ (8 : ℝ) ^ (m / 5) * (8 : ℝ) ^ 8 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hs_ub
      have hm_ub : (5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (m / 5) ≤ (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) := by
        have h5th : ((5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (m / 5)) ^ 5 ≤ ((2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ))) ^ 5 := by
          have h85 : ((8 : ℝ) ^ (m / 5)) ^ 5 ≤ (8 : ℝ) ^ m := by
            rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self m 5)
          have hL : ((5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (m / 5)) ^ 5 ≤ ((5 / 4 : ℝ) ^ 5 * 8) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm m 5, pow_mul, mul_pow]
            exact mul_le_mul_of_nonneg_left h85 (by positivity)
          have hbase : (5 / 4 : ℝ) ^ 5 * 8 ≤ (2 : ℝ) ^ (48 / 10 : ℝ) := by
            have h1 : ((5 / 4 : ℝ) ^ 5 * 8) ^ 5 ≤ ((2 : ℝ) ^ (48 / 10 : ℝ)) ^ 5 := by
              rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h1
          have hR : ((5 / 4 : ℝ) ^ 5 * 8) ^ m ≤ ((2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ))) ^ 5 := by
            calc ((5 / 4 : ℝ) ^ 5 * 8) ^ m
                ≤ ((2 : ℝ) ^ (48 / 10 : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
              _ = (2 : ℝ) ^ ((48 / 10 : ℝ) * (m : ℝ)) := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]
              _ ≤ (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ) * 5) := by
                  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  have : (m : ℝ) ≤ (n : ℝ) / 3 := by
                    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 3); push_cast at this; exact this
                  linarith
              _ = ((2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ))) ^ 5 := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
          exact hL.trans hR
        exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h5th
      have h88 : (8 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (58 : ℝ) := by norm_num
      calc (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m)
          ≤ (5 / 4 : ℝ) ^ m * ((8 : ℝ) ^ (m / 5) * (8 : ℝ) ^ 8) :=
            hcs.trans (mul_le_mul_of_nonneg_left h8s (by positivity))
        _ = (8 : ℝ) ^ 8 * ((5 / 4 : ℝ) ^ m * (8 : ℝ) ^ (m / 5)) := by ring
        _ ≤ (2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) :=
            mul_le_mul h88 hm_ub (by positivity) (by positivity)
    calc ((sR4 m + 1 : ℕ) : ℝ) * (m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m)
        = ((sR4 m + 1 : ℕ) : ℝ) * ((m.choose (sR4 m) : ℝ) * (2 : ℝ) ^ (sR4 m)) := by ring
      _ ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ))) :=
          mul_le_mul hs1 hprod (by positivity) (by positivity)
      _ = _ := by ring
  have hcomb := mul_le_mul hpow_comb (hfracB_R3 hn hBmax)
    (div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le (by positivity) (hL0_denom_R3 hn)).le) (by positivity)
  refine hcomb.trans ?_
  unfold U_badP_R3
  have h59 : (2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (60 : ℝ) := by
    rw [← rpow_add (by norm_num)]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hre : ((n : ℝ) + 1) * (2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) *
      (BmaxR3 n * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))) =
      ((2 : ℝ) ^ (58 : ℝ) * (2 : ℝ) ^ (1 : ℝ)) * (((n : ℝ) + 1) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) *
        BmaxR3 n * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))) := by ring
  have hre2 : ((n : ℝ) + 1) * (2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) *
      BmaxR3 n * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ (60 : ℝ) * (((n : ℝ) + 1) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) *
        BmaxR3 n * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))) := by ring
  rw [hre, hre2]
  exact mul_le_mul_of_nonneg_right h59 (by unfold BmaxR3; positivity)

open Classical in
/-- Single-trial hit probability lower bound for a witness layer `k` (factored out to keep
`l5Miss_R3_le` fast and avoid unfolding `bpOf`). -/
private theorem l5Miss_single_trial_ge 
    {w n P : ℕ} [NeZero P] (hn : 100000 ≤ n) (k0 : ℕ)
    (hPm : P ∈ primeSet (Liu5.L0R3 n) k0)
    (hwm : ∀ c, c ≤ mBlockR4 n → bitsFor c ≤ w) (hwP : bitsFor P ≤ w)
    (wt : Fin n → ℤ) (t : ℤ) (bp : BlockPart n) (r k NM : ℕ)
    (hM_eq : bp.M = blockFin n (mBlockR4 n) r) (hE_eq : bp.E = blockE n (mBlockR4 n))
    (hM_card : bp.M.card = mBlockR4 n) (hmr : (r + 1) * mBlockR4 n ≤ n)
    (hact : activeLayerR5 n k) (hGood : GoodPrime wt bp.M (sR4 (mBlockR4 n)) P)
    (Can : Finset (Finset (Fin n))) (hCan_sub : ∀ c ∈ Can, c ⊆ bp.M)
    (hCan_inj : ∀ c1 ∈ Can, ∀ c2 ∈ Can, c1 ≠ c2 → ∑ i ∈ c1, wt i ≠ ∑ i ∈ c2, wt i)
    (hCan_card : Can.card = NM)
    (cl : AliasCl n) (hcl : cl ∈ aliasClasses wt P t bp) (hzM : cl.2.2.1 ⊆ bp.M)
    (hkm : k ≤ mBlockR4 n)
    (hwit : NM ≤ (mBlockR4 n + 1) * (Can.filter fun c => (symmDiff c cl.2.2.1).card = k).card) :
    let cfg := cfgR3
    let m := mBlockR4 n
    let m₁ := m1Layer cfg m k
    (NM : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) ≤
      E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od => if clHitPred cfg wt P t bp m r cl k od then (1 : ℝ) else 0) := by
  intro cfg m m₁
  obtain ⟨hPrime, hPlo, _⟩ := mem_primeSet hPm
  have hP2 : 2 ≤ P := hPrime.two_le
  have : Fact P.Prime := ⟨hPrime⟩
  have hpar := activeLayerR5_params n k hn hact
  have hKb := activeLayerR5_K_bounds n k hn hact
  set j₁ := j1Layer cfg m k
  set j₂ := j2Layer cfg m k
  set shift : Finset (Fin n) → ℤ := fun M₁ =>
    cl.1 + (∑ i ∈ cl.2.2.2 ∩ blockE1 n m (e1Layer cfg n m k), wt i) +
      (∑ i ∈ cl.2.2.1 ∩ (bp.M \ M₁), wt i) - ∑ i ∈ bp.M \ M₁, wt i
  have hcov := witness_layer_hit_prob_ge hzM wt P shift m₁ j₁ j₂ k (sR4 m)
    (by rw [hM_card]; exact hpar.1) (by rw [hM_card]; exact hkm)
    hpar.2.2.2.1 hpar.2.2.2.2.1 (by rw [hM_card]; exact hpar.2.2.2.2.2.1)
    (by rw [hM_card]; exact hpar.2.2.2.2.2.2.1)
    hpar.2.2.2.2.2.2.2.1 hGood
    (by rw [hM_card]; exact hKb.1)
    (by rw [hM_card]; exact hKb.2.1.trans hPlo.le)
    Can hCan_sub hCan_inj (by rw [hM_card, hCan_card]; exact hwit)
  rw [hM_card, hCan_card] at hcov
  have hpfac : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (n ^ 2)) ^ (m₁ + 2) := by
    have h1 := one_sub_one_sub_pow_le (x := (1 / 2 : ℝ) ^ (n ^ 2)) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (m₁ + 2)
    have h2n : 2 * (m₁ + 2) ≤ 2 ^ (n ^ 2) := by
      have hm_le : m ≤ n := by show n / 3 ≤ n; omega
      have hm1_le : m₁ ≤ m := hpar.1
      have hle1 : 2 * (m₁ + 2) ≤ 2 * (n + 2) := by omega
      have hle2 : 2 * (n + 2) ≤ 2 ^ n := by
        have haux : ∀ u : ℕ, 10 ≤ u → 2 * (u + 2) ≤ 2 ^ u := by
          intro u hu; induction u, hu using Nat.le_induction with
          | base => norm_num
          | succ u hu ih => rw [pow_succ]; omega
        exact haux n (by omega)
      have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
      exact hle1.trans (hle2.trans (Nat.pow_le_pow_right (by norm_num) hnn))
    have h2nR : (2 : ℝ) * ((m₁ + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by exact_mod_cast h2n
    have hpow : ((m₁ + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n ^ 2) ≤ 1 / 2 := by
      have h12 : (1 / 2 : ℝ) ^ (n ^ 2) = 1 / (2 : ℝ) ^ (n ^ 2) := one_div_pow 2 (n ^ 2)
      rw [h12, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let gHit : Finset (Fin n) → ZMod P → ZMod P → ℝ := fun M₁ a s =>
    if M₁.card = m₁ ∧ ∃ c ∈ Can.filter (fun c => (symmDiff c cl.2.2.1).card = k),
      Compatible bp.M M₁ cl.2.2.1 c j₁ j₂ ∧
      affHit a s (intervalLen P (l5LayerK cfg m k)) (((∑ i ∈ c, wt i) + shift M₁ : ℤ) : ZMod P)
    then 1 else 0
  have hdraw := E_l5DrawTrial_ge (w := w) (n := n) (P := P) (m := m) (m₁ := m₁) (r := r)
    (Ka := n ^ 2) hP2 hmr hpar.1 hwm hwP gHit (fun _ _ _ => by unfold gHit; split_ifs <;> norm_num)
  have hmono_hit : E (l5DrawTrial (w := w) P m m₁ (n ^ 2))
      (fun o => o.elim 0 fun d => gHit (shiftSub n m r d.1)
        ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) ≤
      E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od => if clHitPred cfg wt P t bp m r cl k od then (1 : ℝ) else 0) := by
    refine E_mono _ fun od => ?_
    cases od with
    | none =>
      dsimp only [Option.elim]
      split_ifs <;> norm_num
    | some d =>
      rcases d with ⟨S, a0, s0⟩
      dsimp only [Option.elim, gHit]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [clHitPred_def]
        obtain ⟨hM1c, c, hcK, hcomp, hhit⟩ := h1
        have hM₁_sub : shiftSub n m r S ⊆ bp.M := by rw [hM_eq]; exact shiftSub_subset_blockFin n m r S
        have hj₂ : j2Layer cfg m k ≤ (bp.M \ shiftSub n m r S).card := by
          rw [card_sdiff_of_subset hM₁_sub, hM_card, hM1c]; exact hpar.2.2.2.2.2.1
        dsimp only [shift, j₁, j₂] at hcomp hhit
        exact mem_l5TrialFound_of_compatible cfg wt P t bp m k (shiftSub n m r S)
          hM₁_sub hE_eq hj₂ ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) cl hcl c
          (hCan_sub c (mem_filter.mp hcK).1) hcomp hhit
      · norm_num
      · exact le_rfl
  have havg_eq : (∑ M₁ ∈ (blockFin n m r).powersetCard m₁,
      (∑ q ∈ affDom P, gHit M₁ q.1 q.2) / ((affDom P).card : ℝ)) /
      (((blockFin n m r).powersetCard m₁).card : ℝ) =
      (∑ M₁ ∈ bp.M.powersetCard m₁,
        (((affDom P).filter fun p =>
          ∃ c ∈ Can.filter (fun c => (symmDiff c cl.2.2.1).card = k),
            Compatible bp.M M₁ cl.2.2.1 c j₁ j₂ ∧
            affHit p.1 p.2 (intervalLen P (l5LayerK cfg m k)) (((∑ i ∈ c, wt i) + shift M₁ : ℤ) : ZMod P)).card : ℝ) /
          ((affDom P).card : ℝ)) /
        ((bp.M.powersetCard m₁).card : ℝ) := by
    rw [← hM_eq]
    refine congrArg (· / ((bp.M.powersetCard m₁).card : ℝ)) (sum_congr rfl fun M₁ hM₁ => ?_)
    have hM1c : M₁.card = m₁ := (mem_powersetCard.mp hM₁).2
    refine congrArg (· / ((affDom P).card : ℝ)) ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun q _ => ?_
    dsimp only [gHit]
    by_cases hq : ∃ c ∈ Can.filter (fun c => (symmDiff c cl.2.2.1).card = k),
        Compatible bp.M M₁ cl.2.2.1 c j₁ j₂ ∧
        affHit q.1 q.2 (intervalLen P (l5LayerK cfg m k)) (((∑ i ∈ c, wt i) + shift M₁ : ℤ) : ZMod P)
    · rw [if_pos ⟨hM1c, hq⟩, if_pos hq]; norm_num
    · rw [if_neg (fun h => hq h.2), if_neg hq]; norm_num
  rw [havg_eq] at hdraw
  have hmul : (NM : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) ≤
      (1 - (1 / 2 : ℝ) ^ (n ^ 2)) ^ (m₁ + 2) *
        ((NM : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ))) := by
    have h1 : (NM : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) =
        (1 / 2 : ℝ) * ((NM : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ))) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_right hpfac (by positivity)
  exact hmul.trans ((mul_le_mul_of_nonneg_left hcov (by
    have : (1 / 2 : ℝ) ^ (n ^ 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _)).trans (hdraw.trans hmono_hit))

open Classical in
/-- Term 2: Under a good prime `P ∈ primeSet (Liu5.L0R3 n) k0`, the union bound of uncapped
alias-class misses across `l5ScheduleR3 n NM` is at most `U_miss_R3 n`. -/
theorem l5Miss_R3_le 
    {w n P : ℕ} [NeZero P] (hn : 100000 ≤ n) (k0 : ℕ)
    (hPm : P ∈ primeSet (Liu5.L0R3 n) k0)
    (hwm : ∀ c, c ≤ mBlockR4 n → bitsFor c ≤ w) (hwP : bitsFor P ≤ w)
    (wt : Fin n → ℤ) (t : ℤ)
    (hNM : 2 ^ (mBlockR4 n - 18 * n / 1000) < (sumSet wt (bpOf n (mBlockR4 n) wt).M).card)
    (hGood : GoodPrime wt (bpOf n (mBlockR4 n) wt).M (sR4 (mBlockR4 n)) P) :
    let cfg := cfgR3
    let m := mBlockR4 n
    let bp := bpOf n m wt
    let NM := (sumSet wt bp.M).card
    ∑ cl ∈ aliasClasses wt P t bp,
      E (seqL (w := w) (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfg m k) (n ^ 2))
        (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) ≤
      U_miss_R3 n := by
  intro cfg m bp NM
  obtain ⟨hPrime, hPlo, _⟩ := mem_primeSet hPm
  have hP2 : 2 ≤ P := hPrime.two_le
  have : Fact P.Prime := ⟨hPrime⟩
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hbp := bpOf_props hm3 wt
  have hM_eq : bp.M = blockFin n m (bpMIdx n m wt) := bpOf_M_eq n m wt
  have hE_eq : bp.E = blockE n m := by unfold bp bpOf; dsimp only; split_ifs <;> rfl
  have hr_lt : bpMIdx n m wt < 3 := bpMIdx_lt n m wt
  have hmr : (bpMIdx n m wt + 1) * m ≤ n := by nlinarith
  have hNM_pos : 0 < NM := lt_of_le_of_lt (Nat.zero_le _) hNM
  -- Canonical masks for `sumSet wt bp.M`
  have hexCan : ∀ u ∈ sumSet wt bp.M, ∃ c ∈ bp.M.powerset, ∑ i ∈ c, wt i = u := fun u hu => by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hu; exact ⟨c, hc, rfl⟩
  choose canOf hcan_mem hcan_sum using hexCan
  let Can : Finset (Finset (Fin n)) := (sumSet wt bp.M).attach.image fun x => canOf x.1 x.2
  have hCan_sub : ∀ c ∈ Can, c ⊆ bp.M := by
    intro c hc; simp only [Can, mem_image, mem_attach, true_and, Subtype.exists] at hc
    obtain ⟨u, hu, rfl⟩ := hc; exact mem_powerset.mp (hcan_mem u hu)
  have hCan_inj : ∀ c1 ∈ Can, ∀ c2 ∈ Can, c1 ≠ c2 → ∑ i ∈ c1, wt i ≠ ∑ i ∈ c2, wt i := by
    intro c1 h1 c2 h2 hne heq
    simp only [Can, mem_image, mem_attach, true_and, Subtype.exists] at h1 h2
    obtain ⟨u1, hu1, rfl⟩ := h1; obtain ⟨u2, hu2, rfl⟩ := h2
    rw [hcan_sum u1 hu1, hcan_sum u2 hu2] at heq; subst heq; exact hne rfl
  have hCan_card : Can.card = NM := by
    unfold Can; rw [card_image_of_injective]
    · exact card_attach
    · intro x1 x2 heq; apply Subtype.ext
      have := congrArg (fun c => ∑ i ∈ c, wt i) heq
      rwa [hcan_sum x1.1 x1.2, hcan_sum x2.1 x2.2] at this
  have hmiss_cl : ∀ cl ∈ aliasClasses wt P t bp,
      E (seqL (w := w) (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfg m k) (n ^ 2))
        (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
    intro cl hcl
    have hzM : cl.2.2.1 ⊆ bp.M := by
      rw [aliasClasses, mem_filter, allClasses, mem_product, mem_product, mem_product, mem_powerset] at hcl
      exact hcl.1.2.2.1
    obtain ⟨k, hkm, hwit⟩ := exists_witness_layer Can hCan_sub hzM
    rw [hbp.2.2.1] at hkm hwit
    rw [hCan_card] at hwit
    have hk_act : k ∈ l5ActiveLayersR3 n NM := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq]
      have hle_ck : (Can.filter fun c => (symmDiff c cl.2.2.1).card = k).card ≤ m.choose k := by
        rw [← hbp.2.2.1]
        have hsub : (Can.filter fun c => (symmDiff c cl.2.2.1).card = k).image (fun c => symmDiff c cl.2.2.1) ⊆
            bp.M.powersetCard k := by
          intro D hD; obtain ⟨c, hc, rfl⟩ := mem_image.mp hD; have hcf := mem_filter.mp hc
          rw [mem_powersetCard]; refine ⟨fun i hi => ?_, hcf.2⟩
          rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hCan_sub c hcf.1 h1
          · exact hzM h2
        have hinj : Set.InjOn (fun c => symmDiff c cl.2.2.1) (Can.filter fun c => (symmDiff c cl.2.2.1).card = k) := by
          intro c1 _ c2 _ h
          have := congrArg (fun S => symmDiff S cl.2.2.1) h
          simpa only [symmDiff_symmDiff_cancel_right] using this
        calc (Can.filter fun c => (symmDiff c cl.2.2.1).card = k).card
            = ((Can.filter fun c => (symmDiff c cl.2.2.1).card = k).image (fun c => symmDiff c cl.2.2.1)).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ (bp.M.powersetCard k).card := card_le_card hsub
          _ = bp.M.card.choose k := card_powersetCard _ _
      exact ⟨by omega, hwit.trans (Nat.mul_le_mul_left _ hle_ck)⟩
    have hact : activeLayerR5 n k := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk_act
      exact ⟨by omega, le_trans hNM.le hk_act.2⟩
    have hpar := activeLayerR5_params n k hn hact
    have hKb := activeLayerR5_K_bounds n k hn hact
    set m₁ := m1Layer cfg m k
    set j₁ := j1Layer cfg m k
    set j₂ := j2Layer cfg m k
    -- Single-trial hit probability lower bound
    have hq_ge : (NM : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) ≤
        E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od => if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (1 : ℝ) else 0) :=
      l5Miss_single_trial_ge (w := w) hn k0 hPm hwm hwP wt t bp (bpMIdx n m wt) k NM
        hM_eq hE_eq hbp.2.2.1 hmr hact hGood Can hCan_sub hCan_inj hCan_card cl hcl hzM hkm hwit
    set qk := (NM : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ))
    have hqk0 : 0 ≤ qk :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hqk1 : qk ≤ 1 := by
      have hden : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) :=
        mul_pos (mul_pos (by norm_num) (by exact_mod_cast Nat.succ_pos m)) (by exact_mod_cast Nat.choose_pos hkm)
      rw [div_le_one hden]
      have h1 : NM ≤ (m + 1) * m.choose k := by
        simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk_act; exact hk_act.2
      have h1R : (NM : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast h1
      linarith
    have hmiss_1 : E (l5DrawTrial (w := w) P m m₁ (n ^ 2))
        (fun od => if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (0 : ℝ) else 1) ≤ 1 - qk := by
      have hsum : E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od => if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (0 : ℝ) else 1) +
          E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od => if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (1 : ℝ) else 0) = 1 := by
        have hfun : (fun od =>
            (if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (0 : ℝ) else 1) +
            (if clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k od then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := by
          funext od; split_ifs <;> norm_num
        rw [← E_add, hfun, E_const]
      linarith
    have hle_k : E (seqL (w := w) (l5ScheduleR3 n NM) fun k' => l5DrawTrial P m (m1Layer cfg m k') (n ^ 2))
          (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) ≤
        E (seqL (w := w) (l5ScheduleR3 n NM) fun k' => l5DrawTrial P m (m1Layer cfg m k') (n ^ 2))
          (fun ds => if ∀ x ∈ ds, x.1 = k → ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k x.2 then (1 : ℝ) else 0) := by
      refine E_mono _ fun ds => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 fun x hx hxk => hxk ▸ h1 x hx
      · norm_num
      · exact le_rfl
    have hpow_le := E_seqL_all_miss (l5ScheduleR3 n NM)
      (fun k' => l5DrawTrial P m (m1Layer cfg m k') (n ^ 2)) k (clHitPred cfg wt P t bp m (bpMIdx n m wt) cl k)
      (by linarith) (by linarith) hmiss_1
    have hcnt : trialsLayer n m k NM ≤ (l5ScheduleR3 n NM).count k := by
      unfold l5ScheduleR3; rw [List.count_flatMap]
      have h1 : trialsLayer n m k NM = (List.replicate (trialsLayer n m k NM) k).count k := by
        simp [List.count_replicate]
      rw [h1]
      exact List.single_le_sum (l := (l5ActiveLayersR3 n NM).map
        (List.count k ∘ fun k' => List.replicate (trialsLayer n m k' NM) k'))
        (fun _ _ => Nat.zero_le _)
        ((List.replicate (trialsLayer n m k NM) k).count k) (List.mem_map.mpr ⟨k, hk_act, rfl⟩)
    have hpow_mono : (1 - qk) ^ (l5ScheduleR3 n NM).count k ≤ (1 - qk) ^ trialsLayer n m k NM :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hcnt
    have hexp_le := one_sub_pow_le_exp hqk0 hqk1 (trialsLayer n m k NM)
    have hprod_ge : (2 : ℝ) * (n : ℝ) ≤ (trialsLayer n m k NM : ℝ) * qk := by
      have hCk_pos : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
      have hNM_posR : (0 : ℝ) < NM := by exact_mod_cast hNM_pos
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hR_ge : (64 * ((n + 1 : ℕ) : ℝ) ^ 2 * (m.choose k : ℝ)) / (NM : ℝ) ≤
          (trialsLayer n m k NM : ℝ) := by
        unfold trialsLayer
        rw [div_le_iff₀ hNM_posR]
        have hlt := Nat.lt_div_mul_add (a := 64 * (n + 1) ^ 2 * m.choose k + NM - 1) hNM_pos
        have hnat : 64 * (n + 1) ^ 2 * m.choose k ≤
            ((64 * (n + 1) ^ 2 * m.choose k + NM - 1) / NM) * NM := by omega
        have hnatR : ((64 * (n + 1) ^ 2 * m.choose k : ℕ) : ℝ) ≤
            (((64 * (n + 1) ^ 2 * m.choose k + NM - 1) / NM : ℕ) : ℝ) * (NM : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR ⊢; linarith
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ n + 1 by omega)
      have halgQ : ∀ (a b c d : ℝ), b ≠ 0 → c ≠ 0 → d ≠ 0 →
          (64 * a ^ 2 * c / b) * (b / (4 * d * c)) = 16 * a ^ 2 / d :=
        fun a b c d hb hc hd => by field_simp [hb, hc, hd]; ring
      have h1 : (64 * ((n + 1 : ℕ) : ℝ) ^ 2 * (m.choose k : ℝ)) / (NM : ℝ) * qk =
          16 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) :=
        halgQ ((n + 1 : ℕ) : ℝ) (NM : ℝ) (m.choose k : ℝ) ((m + 1 : ℕ) : ℝ)
          hNM_posR.ne' hCk_pos.ne' hm1_pos.ne'
      have h2 : (2 : ℝ) * (n : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm1_pos]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hm1_le ⊢
        nlinarith only [hm1_le, hn0]
      exact h2.trans (by rw [← h1]; exact mul_le_mul_of_nonneg_right hR_ge hqk0)
    have hexp_2 : Real.exp (-((trialsLayer n m k NM : ℝ) * qk)) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      have h1 : Real.exp (-((trialsLayer n m k NM : ℝ) * qk)) ≤ Real.exp (-(2 * (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(2 * (n : ℝ))) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
        rw [rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith only [this]
        nlinarith only [hlog2, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact h1.trans h2
    exact hle_k.trans (hpow_le.trans (hpow_mono.trans (hexp_le.trans hexp_2)))
  have hcardA : ((aliasClasses wt P t bp).card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast card_aliasClasses_le_two_pow wt P t bp
  calc ∑ cl ∈ aliasClasses wt P t bp,
          E (seqL (w := w) (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfg m k) (n ^ 2))
            (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0)
      ≤ ∑ _cl ∈ aliasClasses wt P t bp, (2 : ℝ) ^ (-(2 * (n : ℝ))) := sum_le_sum hmiss_cl
    _ = ((aliasClasses wt P t bp).card : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardA (Real.rpow_nonneg (by norm_num) _)
    _ = U_miss_R3 n := by
        unfold U_miss_R3
        rw [← rpow_add (by norm_num), show (n : ℝ) + -(2 * (n : ℝ)) = -(n : ℝ) by ring]

/-- Term 3: For every `P ∈ primeSet (Liu5.L0R3 n) k0`, expected retained records divided by `capR3 n`
is at most `U_ret_R3 n`. -/
theorem l5Retained_R3_le 
    {w n P : ℕ} [NeZero P] (hn : 100000 ≤ n) (k0 : ℕ)
    (hPm : P ∈ primeSet (Liu5.L0R3 n) k0)
    (hwm : ∀ c, c ≤ mBlockR4 n → bitsFor c ≤ w) (hwP : bitsFor P ≤ w)
    (wt : Fin n → ℤ) (t : ℤ)
    (hNM : 2 ^ (mBlockR4 n - 18 * n / 1000) < (sumSet wt (bpOf n (mBlockR4 n) wt).M).card) :
    let cfg := cfgR3
    let m := mBlockR4 n
    let bp := bpOf n m wt
    let NM := (sumSet wt bp.M).card
    ((l5ScheduleR3 n NM).map fun k =>
      E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
        od.elim 0 fun d =>
          ((l5RetLeft cfg wt P bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ) +
          ((l5RetRight cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ))).sum /
      (capR3 n : ℝ) ≤ U_ret_R3 n := by
  intro cfg m bp NM
  obtain ⟨hPrime, hPlo, _⟩ := mem_primeSet hPm
  have hP2 : 2 ≤ P := hPrime.two_le
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hM_eq : bp.M = blockFin n m (bpMIdx n m wt) := bpOf_M_eq n m wt
  have hr_lt : bpMIdx n m wt < 3 := bpMIdx_lt n m wt
  have hmr : (bpMIdx n m wt + 1) * m ≤ n := by nlinarith
  have hNM_pos : 0 < NM := lt_of_le_of_lt (Nat.zero_le _) hNM
  have hcap_ge := hcap_ge_R3 n
  have hcap_pos : (0 : ℝ) < (capR3 n : ℝ) := lt_of_lt_of_le (by positivity) hcap_ge
  rw [div_le_iff₀ hcap_pos]
  unfold l5ScheduleR3
  rw [sum_flatMap_replicate]
  have hlayer_ret : ∀ k ∈ l5ActiveLayersR3 n NM,
      (trialsLayer n m k NM : ℝ) *
        E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
          od.elim 0 fun d =>
            ((l5RetLeft cfg wt P bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ) +
            ((l5RetRight cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ)) ≤
      260 * (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 11 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
    intro k hk
    have hact : activeLayerR5 n k := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      exact ⟨by omega, le_trans hNM.le hk.2⟩
    have hpar := activeLayerR5_params n k hn hact
    have hKb := activeLayerR5_K_bounds n k hn hact
    have hret_core := activeLayerR5_retained_core n k hn hact
    set m₁ := m1Layer cfg m k
    set m₂ := m - m₁
    set j₁ := j1Layer cfg m k
    set j₂ := j2Layer cfg m k
    set e₁ := e1Layer cfg n m k
    set e₂ := (n - 3 * m) - e₁
    set K := l5LayerK cfg m k
    have hK_eq : K = m₁.choose j₁ * m₂.choose j₂ := rfl
    have hK1 : 1 ≤ K := hKb.1
    have hKP : K ≤ P := hKb.2.1.trans hPlo.le
    have hE_ub := E_l5DrawTrial_le (w := w) (n := n) (P := P) (m := m) (m₁ := m₁) (r := bpMIdx n m wt)
      (Ka := n ^ 2) hP2 hmr hpar.1 hwm hwP
      (fun M₁ a s => ((l5RetLeft cfg wt P bp m k M₁ a s).card : ℝ) + ((l5RetRight cfg wt P t bp m k M₁ a s).card : ℝ))
      (fun _ _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hinner_ub : ∀ M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
        (∑ q ∈ affDom P, (((l5RetLeft cfg wt P bp m k M₁ q.1 q.2).card : ℝ) +
          ((l5RetRight cfg wt P t bp m k M₁ q.1 q.2).card : ℝ))) / ((affDom P).card : ℝ) ≤
        2 * (NM : ℝ) * ((2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) +
          (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ)) := by
      intro M₁ hM₁
      have hM₁' : M₁ ∈ bp.M.powersetCard m₁ := by rw [hM_eq]; exact hM₁
      obtain ⟨hcL, hcR⟩ := hRecCards_R3 cfg hn wt M₁ hM₁'
      rw [sum_add_distrib, add_div]
      have hL : (∑ q ∈ affDom P, ((l5RetLeft cfg wt P bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ) ≤
          2 * ((l5LeftRecs cfg wt bp m k M₁).card : ℝ) / (K : ℝ) :=
        expected_retained_le (P := P) hP2 hK1 hKP (l5LeftRecs cfg wt bp m k M₁)
          (fun r => ((l5LeftKey wt r : ℤ) : ZMod P))
      have hR : (∑ q ∈ affDom P, ((l5RetRight cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ) ≤
          2 * ((l5RightRecs cfg wt bp m k M₁).card : ℝ) / (K : ℝ) :=
        expected_retained_le (P := P) hP2 hK1 hKP (l5RightRecs cfg wt bp m k M₁)
          (fun r => ((l5RightKey wt t r : ℤ) : ZMod P))
      have hK1_pos : (0 : ℝ) < m₁.choose j₁ := by exact_mod_cast Nat.choose_pos hpar.2.2.2.1
      have hK2_pos : (0 : ℝ) < m₂.choose j₂ := by exact_mod_cast Nat.choose_pos hpar.2.2.2.2.2.1
      have hKR : (K : ℝ) = (m₁.choose j₁ : ℝ) * (m₂.choose j₂ : ℝ) := by exact_mod_cast hK_eq
      have hcLR : ((l5LeftRecs cfg wt bp m k M₁).card : ℝ) ≤
          (NM : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) * (m₂.choose j₂ : ℝ) := by exact_mod_cast hcL
      have hcRR : ((l5RightRecs cfg wt bp m k M₁).card : ℝ) ≤
          (NM : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) * (m₁.choose j₁ : ℝ) := by exact_mod_cast hcR
      have hLb : 2 * ((l5LeftRecs cfg wt bp m k M₁).card : ℝ) / (K : ℝ) ≤
          2 * (NM : ℝ) * ((2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ)) := by
        rw [hKR]
        calc 2 * ((l5LeftRecs cfg wt bp m k M₁).card : ℝ) / ((m₁.choose j₁ : ℝ) * (m₂.choose j₂ : ℝ))
            ≤ 2 * ((NM : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) * (m₂.choose j₂ : ℝ)) /
                ((m₁.choose j₁ : ℝ) * (m₂.choose j₂ : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcLR (by norm_num)) (by positivity)
          _ = _ := by field_simp [hK1_pos.ne', hK2_pos.ne']
      have hRb : 2 * ((l5RightRecs cfg wt bp m k M₁).card : ℝ) / (K : ℝ) ≤
          2 * (NM : ℝ) * ((2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ)) := by
        rw [hKR]
        calc 2 * ((l5RightRecs cfg wt bp m k M₁).card : ℝ) / ((m₁.choose j₁ : ℝ) * (m₂.choose j₂ : ℝ))
            ≤ 2 * ((NM : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) * (m₁.choose j₁ : ℝ)) /
                ((m₁.choose j₁ : ℝ) * (m₂.choose j₂ : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcRR (by norm_num)) (by positivity)
          _ = _ := by field_simp [hK1_pos.ne', hK2_pos.ne']
      linarith [hL, hR]
    have hM1_pos : (0 : ℝ) < ((blockFin n m (bpMIdx n m wt)).powersetCard m₁).card := by
      rw [card_powersetCard, card_blockFin hmr]; exact_mod_cast Nat.choose_pos hpar.1
    have hE_ub2 : E (l5DrawTrial (w := w) P m m₁ (n ^ 2)) (fun od =>
          od.elim 0 fun d =>
            ((l5RetLeft cfg wt P bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ) +
            ((l5RetRight cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ)) ≤
        2 * (NM : ℝ) * ((2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) +
          (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ)) := by
      refine hE_ub.trans ?_; rw [div_le_iff₀ hM1_pos]
      calc _ ≤ ∑ _M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
            (2 * (NM : ℝ) * ((2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) +
              (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ))) := sum_le_sum hinner_ub
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have hNM_posR : (0 : ℝ) < NM := by exact_mod_cast hNM_pos
    have halg : ∀ (a b c d₁ f₁ d₂ f₂ : ℝ), b ≠ 0 →
        (65 * a ^ 2 * c / b) * (2 * b * (d₁ / f₁ + d₂ / f₂)) =
        130 * a ^ 2 * (c * d₁ / f₁ + c * d₂ / f₂) := fun a b c d₁ f₁ d₂ f₂ hb => by
      have h1 : (65 * a ^ 2 * c / b) * (2 * b) = 130 * a ^ 2 * c := by field_simp [hb]; ring
      calc (65 * a ^ 2 * c / b) * (2 * b * (d₁ / f₁ + d₂ / f₂))
          = ((65 * a ^ 2 * c / b) * (2 * b)) * (d₁ / f₁ + d₂ / f₂) := by ring
        _ = (130 * a ^ 2 * c) * (d₁ / f₁ + d₂ / f₂) := by rw [h1]
        _ = 130 * a ^ 2 * (c * d₁ / f₁ + c * d₂ / f₂) := by ring
    calc (trialsLayer n m k NM : ℝ) * E _ _
        ≤ (65 * ((n + 1 : ℕ) : ℝ) ^ 2 * (m.choose k : ℝ) / (NM : ℝ)) *
            (2 * (NM : ℝ) * ((2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) +
              (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ))) :=
          mul_le_mul (hR_le_R3 hn hk) hE_ub2
            (E_nonneg _ fun od => by cases od with | none => exact le_rfl | some d => exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ = 130 * ((n + 1 : ℕ) : ℝ) ^ 2 *
            ((m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) +
             (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ)) :=
          halg ((n + 1 : ℕ) : ℝ) (NM : ℝ) (m.choose k : ℝ)
            ((2 : ℝ) ^ (e₁ + m₁ + j₂)) (m₁.choose j₁ : ℝ)
            ((2 : ℝ) ^ (e₂ + m₂ + j₁)) (m₂.choose j₂ : ℝ) hNM_posR.ne'
      _ ≤ 130 * ((n + 1 : ℕ) : ℝ) ^ 2 *
            (2 * ((2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)))) := by
          have hrc1 : (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
              (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := hret_core.1
          have hrc2 : (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ) ≤
              (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := hret_core.2
          exact mul_le_mul_of_nonneg_left (by linarith [hrc1, hrc2]) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = 260 * (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 11 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by ring
  have hlen_act : ((l5ActiveLayersR3 n NM).length : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have h1 : (l5ActiveLayersR3 n NM).length ≤ m + 1 := by
      unfold l5ActiveLayersR3; exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    have hmn : m ≤ n := by clear * - hm_eq; omega
    exact_mod_cast (h1.trans (Nat.succ_le_succ hmn))
  have hsum_act := list_sum_le_const (l5ActiveLayersR3 n NM) _ _ hlayer_ret
  refine hsum_act.trans ?_
  have hmul_len := mul_le_mul_of_nonneg_right hlen_act (by positivity :
    (0 : ℝ) ≤ 260 * (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 11 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)))
  refine hmul_len.trans ?_
  have h260 : (260 : ℝ) * (2 : ℝ) ^ (40 : ℝ) ≤ (2 : ℝ) ^ (60 : ℝ) := by norm_num
  have hexp_mul : (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
        (2 : ℝ) ^ ((482350889 / 1000000000 : ℝ) * (n : ℝ)) := by
    rw [← rpow_add (by norm_num)]; congr 1; ring
  unfold U_ret_R3
  calc ((n + 1 : ℕ) : ℝ) * (260 * (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 11 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)))
      = (260 * (2 : ℝ) ^ (40 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 12 *
          (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
            (2 : ℝ) ^ ((482350889 / 1000000000 : ℝ) * (n : ℝ))) := by
        rw [hexp_mul]; ring
    _ ≤ (2 : ℝ) ^ (60 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 12 *
          (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
            (capR3 n : ℝ)) := by
        exact mul_le_mul h260 (mul_le_mul_of_nonneg_left hcap_ge (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem card_l5CollPairs_eq (cfg : Liu5Cfg) {n P : ℕ} [NeZero P] (w : Fin n → ℤ) (t : ℤ)
    (bp : BlockPart n) (m k : ℕ) (M₁ : Finset (Fin n)) (a s : ZMod P) :
    (l5CollPairs cfg w P t bp m k M₁ a s).card =
      (((l5LeftRecs cfg w bp m k M₁ ×ˢ l5RightRecs cfg w bp m k M₁).filter
          fun pq => l5LeftKey w pq.1 ≠ l5RightKey w t pq.2).filter
        fun pq => (P : ℤ) ∣ (l5LeftKey w pq.1 - l5RightKey w t pq.2) ∧
          affHit a s (intervalLen P (l5LayerK cfg m k)) ((l5LeftKey w pq.1 : ℤ) : ZMod P)).card := by
  congr 1
  ext pq
  simp only [l5CollPairs, l5RetLeft, l5RetRight, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hL, hhitL⟩, ⟨hR, _⟩⟩, hne, hmod⟩
    have hdvd : (P : ℤ) ∣ (l5LeftKey w pq.1 - l5RightKey w t pq.2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact hmod
    exact ⟨⟨⟨hL, hR⟩, hne⟩, hdvd, hhitL⟩
  · rintro ⟨⟨⟨hL, hR⟩, hne⟩, hdvd, hhitL⟩
    have hmod : ((l5LeftKey w pq.1 : ℤ) : ZMod P) = ((l5RightKey w t pq.2 : ℤ) : ZMod P) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
    exact ⟨⟨⟨hL, hhitL⟩, ⟨hR, by rwa [← hmod]⟩⟩, hne, hmod⟩

/-- Per-`M₁` prime-averaged colliding-pairs bound (factored out to keep `l5Pairs_R3_le` fast
and avoid unfolding `bpOf`). -/
private theorem l5Pairs_per_M1_le (cfg : Liu5Cfg) {n : ℕ} (hn : 100000 ≤ n) (k0 B : ℕ)
    (hk0 : 2 * (Liu5.L0R3 n + k0) ≤ 2 ^ k0) (wt : Fin n → ℤ) (t : ℤ)
    (hBt : 2 * (∑ i : Fin n, |wt i|) + |t| < (2 : ℤ) ^ B)
    (bp : BlockPart n) (k NM : ℕ) (M₁ : Finset (Fin n))
    (hM₁sub : M₁ ⊆ bp.M) (hE_eq : bp.E = blockE n (mBlockR4 n))
    (hK1 : 1 ≤ l5LayerK cfg (mBlockR4 n) k) (hKL0 : l5LayerK cfg (mBlockR4 n) k ≤ 2 ^ Liu5.L0R3 n)
    (hm1_le : m1Layer cfg (mBlockR4 n) k ≤ mBlockR4 n)
    (hcL : (l5LeftRecs cfg wt bp (mBlockR4 n) k M₁).card ≤
      NM * 2 ^ (e1Layer cfg n (mBlockR4 n) k + m1Layer cfg (mBlockR4 n) k + j2Layer cfg (mBlockR4 n) k) *
        (mBlockR4 n - m1Layer cfg (mBlockR4 n) k).choose (j2Layer cfg (mBlockR4 n) k))
    (hcR : (l5RightRecs cfg wt bp (mBlockR4 n) k M₁).card ≤
      NM * 2 ^ (n - 3 * mBlockR4 n - e1Layer cfg n (mBlockR4 n) k +
          (mBlockR4 n - m1Layer cfg (mBlockR4 n) k) + j1Layer cfg (mBlockR4 n) k) *
        (m1Layer cfg (mBlockR4 n) k).choose (j1Layer cfg (mBlockR4 n) k)) :
    let m := mBlockR4 n
    let j₁ := j1Layer cfg m k
    let j₂ := j2Layer cfg m k
    avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
      if hP : P = 0 then (0 : ℝ)
      else
        haveI : NeZero P := ⟨hP⟩
        (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ)) ≤
      ((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
        (2 * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)))) := by
  intro m j₁ j₂
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hL0_ge : 2 ≤ Liu5.L0R3 n := by unfold Liu5.L0R3; omega
  set m₁ := m1Layer cfg m k
  set m₂ := m - m₁
  set K := l5LayerK cfg m k
  let Pairs := (l5LeftRecs cfg wt bp m k M₁ ×ˢ l5RightRecs cfg wt bp m k M₁).filter
    fun pq => l5LeftKey wt pq.1 ≠ l5RightKey wt t pq.2
  have havg_congr : avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
      if hP : P = 0 then (0 : ℝ)
      else
        haveI : NeZero P := ⟨hP⟩
        (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ)) =
      avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          (∑ q ∈ affDom P,
            ((Pairs.filter fun pq => (P : ℤ) ∣ (l5LeftKey wt pq.1 - l5RightKey wt t pq.2) ∧
                affHit q.1 q.2 (intervalLen P K) ((l5LeftKey wt pq.1 : ℤ) : ZMod P)).card : ℝ)) /
            ((affDom P).card : ℝ)) := by
    unfold avg
    refine congrArg (· / ((primeSet (Liu5.L0R3 n) k0).card : ℝ)) (sum_congr rfl fun P hPm => ?_)
    have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    dsimp only
    rw [dif_neg hP0, dif_neg hP0]
    refine congrArg (· / ((@affDom P ⟨hP0⟩).card : ℝ)) (sum_congr rfl fun q _ => ?_)
    exact congrArg (Nat.cast : ℕ → ℝ) (@card_l5CollPairs_eq cfg n P ⟨hP0⟩ wt t bp m k M₁ q.1 q.2)
  have hnz := expected_nonzero_pairs_sum_le (Liu5.L0R3 n) k0 B K hL0_ge hk0 hK1 hKL0 Pairs
    (fun pq => l5LeftKey wt pq.1) (fun pq => l5RightKey wt t pq.2)
    (fun pq hpq => (mem_filter.mp hpq).2)
    (fun pq hpq => by
      have hmem := mem_product.mp (mem_filter.mp hpq).1
      have habs := l5Key_diff_abs_le cfg wt t bp m k M₁ hM₁sub hE_eq pq.1 hmem.1 pq.2 hmem.2
      have hlt : |l5LeftKey wt pq.1 - l5RightKey wt t pq.2| < (2 : ℤ) ^ B := lt_of_le_of_lt habs hBt
      have : ((l5LeftKey wt pq.1 - l5RightKey wt t pq.2).natAbs : ℤ) < (2 : ℤ) ^ B := by rwa [Int.natCast_natAbs]
      exact_mod_cast this)
  refine havg_congr.le.trans (hnz.trans ?_)
  have he1_le : e1Layer cfg n m k ≤ n - 3 * m := by unfold e1Layer; exact Nat.zero_le _
  have hPair_card : Pairs.card ≤ NM * NM * 2 ^ (n - 2 * m + j₁ + j₂) * K := by
    have hsum_exp : (e1Layer cfg n m k + m₁ + j₂) + ((n - 3 * m - e1Layer cfg n m k) + m₂ + j₁) =
        n - 2 * m + j₁ + j₂ := by omega
    calc Pairs.card ≤ (l5LeftRecs cfg wt bp m k M₁ ×ˢ l5RightRecs cfg wt bp m k M₁).card := card_filter_le _ _
      _ = (l5LeftRecs cfg wt bp m k M₁).card * (l5RightRecs cfg wt bp m k M₁).card := card_product _ _
      _ ≤ (NM * 2 ^ (e1Layer cfg n m k + m₁ + j₂) * m₂.choose j₂) *
          (NM * 2 ^ (n - 3 * m - e1Layer cfg n m k + m₂ + j₁) * m₁.choose j₁) := Nat.mul_le_mul hcL hcR
      _ = NM * NM * (2 ^ (e1Layer cfg n m k + m₁ + j₂) * 2 ^ (n - 3 * m - e1Layer cfg n m k + m₂ + j₁)) *
          (m₁.choose j₁ * m₂.choose j₂) := by ring
      _ = NM * NM * 2 ^ (n - 2 * m + j₁ + j₂) * K := by rw [← pow_add, hsum_exp]; rfl
  have hPairR : (Pairs.card : ℝ) ≤ (NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂) * (K : ℝ) := by
    exact_mod_cast hPair_card
  have hK0R : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hB0 : (0 : ℝ) ≤ (B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)) :=
    div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le (by positivity) (hL0_denom_R3 hn)).le
  calc (Pairs.card : ℝ) * (2 / (K : ℝ)) * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)))
      ≤ ((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂) * (K : ℝ)) *
          (2 / (K : ℝ)) * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPairR (div_nonneg (by norm_num) hK0R.le)) hB0
    _ = _ := by field_simp [hK0R.ne']

/-- Term 4: Averaged over `P ∈ primeSet (Liu5.L0R3 n) k0`, expected nonzero colliding pairs divided by
`capR3 n` is at most `U_pair_R3 n`. Retains the `2^{-d_M n}` pair-count bonus via `hNM_hi`! -/
theorem l5Pairs_R3_le 
    {w n : ℕ} (hn : 100000 ≤ n) (k0 B : ℕ)
    (hk0 : 2 * (Liu5.L0R3 n + k0) ≤ 2 ^ k0) (hBmax : (B : ℝ) ≤ BmaxR3 n)
    (hwm : ∀ c, c ≤ mBlockR4 n → bitsFor c ≤ w)
    (hwP : ∀ P ∈ primeSet (Liu5.L0R3 n) k0, bitsFor P ≤ w)
    (wt : Fin n → ℤ) (t : ℤ) (hBt : 2 * (∑ i : Fin n, |wt i|) + |t| < (2 : ℤ) ^ B)
    (hNM_lo : 2 ^ (mBlockR4 n - 18 * n / 1000) < (sumSet wt (bpOf n (mBlockR4 n) wt).M).card)
     :
    let cfg := cfgR3
    let m := mBlockR4 n
    let bp := bpOf n m wt
    let NM := (sumSet wt bp.M).card
    avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
      if hP : P = 0 then (0 : ℝ)
      else
        haveI : NeZero P := ⟨hP⟩
        ((l5ScheduleR3 n NM).map fun k =>
          E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
            od.elim 0 fun d =>
              ((l5CollPairs cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1)
                ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ))).sum / (capR3 n : ℝ)) ≤
      U_pair_R3 n := by
  intro cfg m bp NM
  have hm_eq : m = n / 3 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hL0_ge : 2 ≤ Liu5.L0R3 n := by unfold Liu5.L0R3; omega
  have hbp := bpOf_props hm3 wt
  have hM_eq : bp.M = blockFin n m (bpMIdx n m wt) := bpOf_M_eq n m wt
  have hE_eq : bp.E = blockE n m := by unfold bp bpOf; dsimp only; split_ifs <;> rfl
  have hr_lt : bpMIdx n m wt < 3 := bpMIdx_lt n m wt
  have hmr : (bpMIdx n m wt + 1) * m ≤ n := by nlinarith
  have hNM_pos : 0 < NM := lt_of_le_of_lt (Nat.zero_le _) hNM_lo
  have hcap_ge := hcap_ge_R3 n
  have hcap_pos : (0 : ℝ) < (capR3 n : ℝ) := lt_of_lt_of_le (by positivity) hcap_ge
  let pairUnif : ℕ → ℕ → ℝ := fun P k =>
    if hP : P = 0 then 0
    else
      haveI : NeZero P := ⟨hP⟩
      (∑ M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard (m1Layer cfg m k),
        (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ)) /
      (((blockFin n m (bpMIdx n m wt)).powersetCard (m1Layer cfg m k)).card : ℝ)
  have hpair_pt : ∀ P ∈ primeSet (Liu5.L0R3 n) k0,
      (if hP : P = 0 then (0 : ℝ)
       else
         haveI : NeZero P := ⟨hP⟩
         ((l5ScheduleR3 n NM).map fun k =>
           E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
             od.elim 0 fun d =>
               ((l5CollPairs cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1)
                 ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ))).sum / (capR3 n : ℝ)) ≤
      ((l5ActiveLayersR3 n NM).map fun k => (trialsLayer n m k NM : ℝ) * pairUnif P k).sum / (capR3 n : ℝ) := by
    intro P hPm
    obtain ⟨hPrime, _, _⟩ := mem_primeSet hPm
    have hP0 : P ≠ 0 := hPrime.ne_zero
    have hP2 : 2 ≤ P := hPrime.two_le
    haveI : NeZero P := ⟨hP0⟩
    rw [dif_neg hP0]
    refine div_le_div_of_nonneg_right ?_ hcap_pos.le
    unfold l5ScheduleR3; rw [sum_flatMap_replicate]
    have hmap_le : ∀ (L : List ℕ) (f g : ℕ → ℝ), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg; induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a List.mem_cons_self) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
    refine hmap_le _ _ _ fun k hk => ?_
    have hact : activeLayerR5 n k := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      exact ⟨by omega, le_trans hNM_lo.le hk.2⟩
    have hpar := activeLayerR5_params n k hn hact
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [pairUnif, dif_neg hP0]
    exact E_l5DrawTrial_le (w := w) (n := n) (P := P) (m := m) (m₁ := m1Layer cfg m k) (r := bpMIdx n m wt)
      (Ka := n ^ 2) hP2 hmr hpar.1 hwm (hwP P hPm)
      (fun M₁ a s => ((l5CollPairs cfg wt P t bp m k M₁ a s).card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
  refine (avg_le_avg' _ _ _ hpair_pt).trans ?_
  have havg_eq : avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
      ((l5ActiveLayersR3 n NM).map fun k => (trialsLayer n m k NM : ℝ) * pairUnif P k).sum / (capR3 n : ℝ)) =
      ((l5ActiveLayersR3 n NM).map fun k => (trialsLayer n m k NM : ℝ) * avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k)).sum /
        (capR3 n : ℝ) := by
    have havg_div : ∀ (f : ℕ → ℝ) (c : ℝ), avg (primeSet (Liu5.L0R3 n) k0) (fun P => f P / c) = avg (primeSet (Liu5.L0R3 n) k0) f / c := by
      intro f c; unfold avg; rw [← sum_div, div_right_comm]
    have havg_mul : ∀ (c : ℝ) (f : ℕ → ℝ), avg (primeSet (Liu5.L0R3 n) k0) (fun P => c * f P) = c * avg (primeSet (Liu5.L0R3 n) k0) f := by
      intro c f; unfold avg; rw [← mul_sum, mul_div_assoc]
    rw [havg_div, avg_list_sum]
    congr 1; congr 1; refine List.map_congr_left fun k _ => havg_mul _ _
  rw [havg_eq, div_le_iff₀ hcap_pos]
  have hlayer_pair : ∀ k ∈ l5ActiveLayersR3 n NM,
      (trialsLayer n m k NM : ℝ) * avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k) ≤
        130 * (2 : ℝ) ^ (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n *
          (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
    intro k hk
    have hact : activeLayerR5 n k := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      exact ⟨by omega, le_trans hNM_lo.le hk.2⟩
    have hpar := activeLayerR5_params n k hn hact
    have hKb := activeLayerR5_K_bounds n k hn hact
    set m₁ := m1Layer cfg m k
    set m₂ := m - m₁
    set j₁ := j1Layer cfg m k
    set j₂ := j2Layer cfg m k
    set K := l5LayerK cfg m k
    have hK1 : 1 ≤ K := hKb.1
    have hKL0 : K ≤ 2 ^ Liu5.L0R3 n := hKb.2.1
    have hM1_pos : (0 : ℝ) < ((blockFin n m (bpMIdx n m wt)).powersetCard m₁).card := by
      rw [card_powersetCard, card_blockFin hmr]; exact_mod_cast Nat.choose_pos hpar.1
    have hswap_M1 : avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k) =
        (∑ M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
          avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
            if hP : P = 0 then (0 : ℝ)
            else
              haveI : NeZero P := ⟨hP⟩
              (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ))) /
        (((blockFin n m (bpMIdx n m wt)).powersetCard m₁).card : ℝ) := by
      unfold avg
      have h1 : ∀ P ∈ primeSet (Liu5.L0R3 n) k0, pairUnif P k =
          (∑ M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
            if hP : P = 0 then (0 : ℝ)
            else
              haveI : NeZero P := ⟨hP⟩
              (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ)) /
          (((blockFin n m (bpMIdx n m wt)).powersetCard m₁).card : ℝ) := by
        intro P hPm; have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero; simp only [pairUnif, dif_neg hP0]; rfl
      rw [sum_congr rfl h1, ← sum_div, div_right_comm, sum_comm, sum_div]
    have hper_M1 : ∀ M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
        avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
          if hP : P = 0 then (0 : ℝ)
          else
            haveI : NeZero P := ⟨hP⟩
            (∑ q ∈ affDom P, ((l5CollPairs cfg wt P t bp m k M₁ q.1 q.2).card : ℝ)) / ((affDom P).card : ℝ)) ≤
        ((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
          (2 * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)))) := by
      intro M₁ hM₁
      have hM₁' : M₁ ∈ bp.M.powersetCard m₁ := by rw [hM_eq]; exact hM₁
      obtain ⟨hcL, hcR⟩ := hRecCards_R3 cfg hn wt M₁ hM₁'
      exact l5Pairs_per_M1_le cfg hn k0 B hk0 wt t hBt bp k NM M₁ (mem_powersetCard.mp hM₁').1 hE_eq
        hK1 hKL0 hpar.1 hcL hcR
    have havg_ub : avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k) ≤
        ((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
          (2 * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)))) := by
      rw [hswap_M1, div_le_iff₀ hM1_pos]
      calc _ ≤ ∑ _M₁ ∈ (blockFin n m (bpMIdx n m wt)).powersetCard m₁,
            (((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
              (2 * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))))) := sum_le_sum hper_M1
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have hNM_posR : (0 : ℝ) < NM := by exact_mod_cast hNM_pos
    have hNM_ck : NM ≤ (m + 1) * m.choose k := by
      simp only [l5ActiveLayersR3, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk; exact hk.2
    have hCk_NM_bd : (m.choose k : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂) ≤
        ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((1 + 1672194 / 300000000 : ℝ) * (n : ℝ)) := by
      have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have h1 : (m.choose k : ℝ) * (NM : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (m.choose k : ℝ) ^ 2 := by
        have hNM_R : (NM : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hNM_ck
        have hmn : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ n + 1 by omega)
        calc (m.choose k : ℝ) * (NM : ℝ) ≤ (m.choose k : ℝ) * (((n + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left (hNM_R.trans (mul_le_mul_of_nonneg_right hmn (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
          _ = ((n + 1 : ℕ) : ℝ) * (m.choose k : ℝ) ^ 2 := by ring
      set tR : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
      have hCk2 : (m.choose k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2)) := by
        have hq := choose_le_quad_binEnt m k (by omega) hact.1
        dsimp only at hq
        calc (m.choose k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
          _ = _ := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; ring
      have hj12_R : ((j₁ + j₂ : ℕ) : ℝ) ≤ ((16721939 / 1000000000 : ℝ) + 4 * tR ^ 2) * (m : ℝ) + 1 := by
        have hsum_le : j₁ + j₂ ≤ sSumLayer m k := by
          have hj12_eq : j₁ + j₂ = jBigLayer m k + jSmlLayer m k := by
            dsimp only [j₁, j₂]; unfold j1Layer j2Layer; split_ifs <;> omega
          rw [hj12_eq]; unfold jBigLayer jSmlLayer
          have hle : djLayer m k ≤ sSumLayer m k := by
            set d : ℕ := absDiff2 m k
            have hm_ge : 33333 ≤ m := by omega
            have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
            have h1 : (djLayer m k : ℝ) ≤ (3961 / 20000 : ℝ) * (d : ℝ) := by
              unfold djLayer; have a := Nat.cast_div_le (α := ℝ) (m := 3961 * d) (n := 20000)
              push_cast at a; linarith only [a]
            have h2 : (16721939 / 1000000000 : ℝ) * (m : ℝ) + (d : ℝ) ^ 2 / (m : ℝ) - 2 ≤ (sSumLayer m k : ℝ) := by
              unfold sSumLayer
              have a1 := Nat.lt_div_mul_add (a := 16721939 * m) (show 0 < 1000000000 by norm_num)
              have a2 := Nat.lt_div_mul_add (a := d * d) (show 0 < m by omega)
              have r1 : (16721939 : ℝ) * (m : ℝ) < ((16721939 * m / 1000000000 : ℕ) : ℝ) * 1000000000 + 1000000000 := by exact_mod_cast a1
              have r2 : (d : ℝ) * (d : ℝ) < ((d * d / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast a2
              have b1 : (16721939 / 1000000000 : ℝ) * (m : ℝ) - 1 ≤ ((16721939 * m / 1000000000 : ℕ) : ℝ) := by linarith only [r1]
              have b2 : (d : ℝ) ^ 2 / (m : ℝ) - 1 ≤ ((d * d / m : ℕ) : ℝ) := by
                have hlt : (d : ℝ) ^ 2 / (m : ℝ) < ((d * d / m : ℕ) : ℝ) + 1 := by
                  rw [div_lt_iff₀ hmR]; nlinarith only [r2]
                linarith only [hlt]
              push_cast; linarith only [b1, b2]
            have h3 : (3961 / 20000 : ℝ) * (d : ℝ) ≤ (16721939 / 1000000000 : ℝ) * (m : ℝ) + (d : ℝ) ^ 2 / (m : ℝ) - 0.006 * (m : ℝ) := by
              have hsq : (0 : ℝ) ≤ ((d : ℝ) - (3961 / 40000 : ℝ) * (m : ℝ)) ^ 2 := sq_nonneg _
              have hmul : (3961 / 20000 : ℝ) * (d : ℝ) * (m : ℝ) ≤ ((16721939 / 1000000000 - 0.006 : ℝ) * (m : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
                nlinarith only [hsq, sq_nonneg (m : ℝ)]
              have hdiv := div_le_div_of_nonneg_right hmul hmR.le
              field_simp [hmR.ne'] at hdiv ⊢; linarith only [hdiv]
            have hm_geR : (33333 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
            exact_mod_cast (show (djLayer m k : ℝ) ≤ (sSumLayer m k : ℝ) by linarith only [h1, h2, h3, hm_geR])
          omega
        have h1' : (sSumLayer m k : ℝ) ≤ (16721939 / 1000000000 : ℝ) * (m : ℝ) + (absDiff2 m k : ℝ) ^ 2 / (m : ℝ) := by
          unfold sSumLayer; push_cast
          have a1 := Nat.cast_div_le (α := ℝ) (m := 16721939 * m) (n := 1000000000)
          have a2 := Nat.cast_div_le (α := ℝ) (m := absDiff2 m k * absDiff2 m k) (n := m)
          push_cast at a1 a2
          have ha1 : (16721939 * (m : ℝ)) / 1000000000 = (16721939 / 1000000000 : ℝ) * (m : ℝ) := by ring
          have ha2 : ((absDiff2 m k : ℝ) * (absDiff2 m k : ℝ)) / (m : ℝ) = (absDiff2 m k : ℝ) ^ 2 / (m : ℝ) := by ring
          linarith only [a1, a2, ha1, ha2]
        have hd_eq : (absDiff2 m k : ℝ) ^ 2 / (m : ℝ) = 4 * tR ^ 2 * (m : ℝ) := by
          dsimp only [tR]; field_simp [hmR.ne']; ring
        have hcast : ((j₁ + j₂ : ℕ) : ℝ) ≤ (sSumLayer m k : ℝ) := by exact_mod_cast hsum_le
        linarith only [hcast, h1', hd_eq]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_hi : Real.log 2 < 1 := by have h := log2_bounds.2; norm_num at h ⊢; linarith
      have hquad_neg : (4 - 4 / Real.log 2) * tR ^ 2 ≤ 0 := by
        have h4 : 4 ≤ 4 / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by linarith)
        nlinarith [sq_nonneg tR]
      have hm_le_n3 : (m : ℝ) ≤ (n : ℝ) / 3 := by
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := 3); push_cast at this; exact this
      have hexp_le : 2 * (m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2) + ((n - 2 * m + j₁ + j₂ : ℕ) : ℝ) ≤
          5 + (1 + 1672194 / 300000000 : ℝ) * (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 2 * m ≤ n)]; push_cast
        have hq' : (4 - 4 / Real.log 2) * tR ^ 2 * (m : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hquad_neg hmR.le
        have h1' : (16721939 / 1000000000 : ℝ) * (m : ℝ) ≤ (1672194 / 300000000 : ℝ) * (n : ℝ) := by
          linarith only [hm_le_n3]
        have heq_l : 2 * (m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2) + ((n : ℝ) - 2 * (m : ℝ)) +
            (((16721939 / 1000000000 : ℝ) + 4 * tR ^ 2) * (m : ℝ) + 1) =
            1 + (n : ℝ) + (16721939 / 1000000000 : ℝ) * (m : ℝ) + (4 - 4 / Real.log 2) * tR ^ 2 * (m : ℝ) := by ring
        push_cast at hj12_R
        linarith only [hj12_R, heq_l, hq', h1']
      calc (m.choose k : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)
          ≤ ((n + 1 : ℕ) : ℝ) * ((m.choose k : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)); linarith
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2)) *
              (2 : ℝ) ^ ((n - 2 * m + j₁ + j₂ : ℕ) : ℝ)) := by
            rw [rpow_natCast]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCk2 (by positivity)) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m : ℝ) * (1 - (2 / Real.log 2) * tR ^ 2) + ((n - 2 * m + j₁ + j₂ : ℕ) : ℝ)) := by
            rw [← rpow_add (by norm_num)]
        _ ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 + (1 + 1672194 / 300000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((1 + 1672194 / 300000000 : ℝ) * (n : ℝ)) := by
            rw [rpow_add (by norm_num)]; ring
    have hpair_nn : 0 ≤ avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k) := by
      unfold avg
      exact div_nonneg (sum_nonneg fun P _ => by
        unfold pairUnif; split_ifs
        · exact le_rfl
        · exact div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hB0 : (0 : ℝ) ≤ (B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2)) :=
      div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le (by positivity) (hL0_denom_R3 hn)).le
    have halgP : ∀ (a b c p f : ℝ), b ≠ 0 →
        (65 * a ^ 2 * c / b) * ((b * b * p) * (2 * f)) = 130 * a ^ 2 * (c * b * p) * f :=
      fun a b c p f hb => by field_simp [hb]; ring
    calc (trialsLayer n m k NM : ℝ) * avg (primeSet (Liu5.L0R3 n) k0) (fun P => pairUnif P k)
        ≤ (65 * ((n + 1 : ℕ) : ℝ) ^ 2 * (m.choose k : ℝ) / (NM : ℝ)) *
            (((NM : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
              (2 * ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))))) :=
          mul_le_mul (hR_le_R3 hn hk) havg_ub hpair_nn
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ = 130 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((m.choose k : ℝ) * (NM : ℝ) * (2 : ℝ) ^ (n - 2 * m + j₁ + j₂)) *
            ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))) :=
          halgP ((n + 1 : ℕ) : ℝ) (NM : ℝ) (m.choose k : ℝ) ((2 : ℝ) ^ (n - 2 * m + j₁ + j₂))
            ((B : ℝ) / ((Liu5.L0R3 n : ℝ) * ((2 : ℝ) ^ Liu5.L0R3 n - 2))) hNM_posR.ne'
      _ ≤ 130 * ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((1 + 1672194 / 300000000 : ℝ) * (n : ℝ))) *
            (BmaxR3 n * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCk_NM_bd (mul_nonneg (by norm_num) (sq_nonneg _)))
            (hfracB_R3 hn hBmax) hB0 (by positivity)
      _ ≤ 130 * (2 : ℝ) ^ (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n *
            (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
          have h51 : (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by
            rw [← rpow_add (by norm_num)]; norm_num
          have he : (2 : ℝ) ^ ((1 + 1672194 / 300000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ)) ≤
              (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
            rw [← rpow_add (by norm_num)]
            exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          calc _ = 130 * ((2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (1 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n *
                ((2 : ℝ) ^ ((1 + 1672194 / 300000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))) := by ring
            _ ≤ 130 * (2 : ℝ) ^ (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
              rw [h51]; exact mul_le_mul_of_nonneg_left he (by unfold BmaxR3; positivity)
  have hlen_act : ((l5ActiveLayersR3 n NM).length : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have h1 : (l5ActiveLayersR3 n NM).length ≤ m + 1 := by
      unfold l5ActiveLayersR3; exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    have hmn : m ≤ n := by clear * - hm_eq; omega
    exact_mod_cast (h1.trans (Nat.succ_le_succ hmn))
  have hsum_act := list_sum_le_const (l5ActiveLayersR3 n NM) _ _ hlayer_pair
  refine hsum_act.trans ?_
  have hmul_len := mul_le_mul_of_nonneg_right hlen_act (by unfold BmaxR3; positivity :
    (0 : ℝ) ≤ 130 * (2 : ℝ) ^ (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n *
      (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)))
  refine hmul_len.trans ?_
  have h130 : (130 : ℝ) * (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
  have hexp_mul : (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
        (2 : ℝ) ^ ((482350889 / 1000000000 : ℝ) * (n : ℝ)) := by
    rw [← rpow_add (by norm_num)]; congr 1; ring
  unfold U_pair_R3
  calc ((n + 1 : ℕ) : ℝ) * (130 * (2 : ℝ) ^ (6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * BmaxR3 n *
          (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)))
      = (130 * (2 : ℝ) ^ (6 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 4 * (BmaxR3 n *
          (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
            (2 : ℝ) ^ ((482350889 / 1000000000 : ℝ) * (n : ℝ)))) := by
        rw [hexp_mul]; ring
    _ ≤ (2 : ℝ) ^ (20 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 4 * (BmaxR3 n *
          (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ)) *
            (capR3 n : ℝ))) := by
        refine mul_le_mul h130 ?_ (by unfold BmaxR3; positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_ge (by unfold BmaxR3; positivity))
          (by positivity)
    _ = _ := by ring

/-! ## 3. Master Stage Error Theorem `l5Stage_err_R3` -/

open Classical in
/-- Abstract pointwise error decomposition for an online-capped evaluator (avoids unfolding `AliasCl`
or `l5TrialFound` inside `ite` decidability checks). -/
private theorem l5_err_decomp_aux {α β : Type} [DecidableEq α] (A S : Finset α) (ds : List β) (cost cap : ℕ)
    (hcap_pos : (0 : ℝ) < (cap : ℝ)) (hit : α → β → Prop)
    (hsound : S ⊆ A) (hcomp : cost ≤ cap → ∀ a ∈ A, (∃ x ∈ ds, hit a x) → a ∈ S) :
    (if S = A then (0 : ℝ) else 1) ≤
      (∑ a ∈ A, if ∀ x ∈ ds, ¬ hit a x then (1 : ℝ) else 0) + (cost : ℝ) / (cap : ℝ) := by
  by_cases hcap : cost ≤ cap
  · by_cases heq : S = A
    · rw [if_pos heq]
      exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    · rw [if_neg heq]
      have hmiss : ∃ a ∈ A, ∀ x ∈ ds, ¬ hit a x := by
        by_contra hall; push Not at hall; apply heq
        exact Subset.antisymm hsound fun a ha => hcomp hcap a ha (hall a ha)
      obtain ⟨a, haA, haM⟩ := hmiss
      have h1 : (1 : ℝ) ≤ ∑ a' ∈ A, if ∀ x ∈ ds, ¬ hit a' x then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if ∀ x ∈ ds, ¬ hit a x then 1 else 0 := (if_pos haM).symm
          _ ≤ _ := single_le_sum (f := fun a' => if ∀ x ∈ ds, ¬ hit a' x then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) haA
      linarith [show (0 : ℝ) ≤ (cost : ℝ) / (cap : ℝ) by positivity]
  · have hgt : (cap : ℝ) ≤ (cost : ℝ) := by exact_mod_cast (show cap ≤ cost by omega)
    have hge1 : (1 : ℝ) ≤ (cost : ℝ) / (cap : ℝ) := (one_le_div hcap_pos).mpr hgt
    have hsum0 : (0 : ℝ) ≤ ∑ a' ∈ A, if ∀ x ∈ ds, ¬ hit a' x then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hle1 : (if S = A then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    linarith

open Classical in
theorem l5Stage_err_R3 
    {w n : ℕ} (hn : 100000 ≤ n) (k0 B : ℕ)
    (hk0 : 2 * (Liu5.L0R3 n + k0) ≤ 2 ^ k0) (hBmax : (B : ℝ) ≤ BmaxR3 n)
    (hwm : ∀ c, c ≤ mBlockR4 n → bitsFor c ≤ w)
    (hwP : ∀ P ∈ primeSet (Liu5.L0R3 n) k0, bitsFor P ≤ w)
    (wt : Fin n → ℤ) (t : ℤ) (hBt : 2 * (∑ i : Fin n, |wt i|) + |t| < (2 : ℤ) ^ B)
    (hNM_lo : 2 ^ (mBlockR4 n - 18 * n / 1000) < (sumSet wt (bpOf n (mBlockR4 n) wt).M).card)
    
    (eval : (P : ℕ) → List (ℕ × Option (Finset ℕ × ℕ × ℕ)) → Finset (AliasCl n))
    (heval : ∀ P (_hP : NeZero P), P ∈ primeSet (Liu5.L0R3 n) k0 →
      L5EvalSpec (cfgR3) wt P t (bpOf n (mBlockR4 n) wt) (mBlockR4 n) (bpMIdx n (mBlockR4 n) wt)
        (capR3 n) (eval P)) :
    let cfg := cfgR3
    let m := mBlockR4 n
    let bp := bpOf n m wt
    let NM := (sumSet wt bp.M).card
    avg (primeSet (Liu5.L0R3 n) k0) (fun P =>
      E (l5StageProg cfg (w := w) P m (n ^ 2) (l5ScheduleR3 n NM) (eval P))
        (fun S => if S = aliasClasses wt P t bp then (0 : ℝ) else 1)) ≤
      UES_R3 n := by
  intro cfg m bp NM
  have hL0_ge : 2 ≤ Liu5.L0R3 n := by unfold Liu5.L0R3; omega
  have hneP := primeSet_nonempty (Liu5.L0R3 n) k0 hL0_ge hk0
  have hcap_pos : (0 : ℝ) < (capR3 n : ℝ) := lt_of_lt_of_le (by positivity) (hcap_ge_R3 n)
  let retPart : ℕ → ℝ := fun P =>
    if hP : P = 0 then 0
    else
      haveI : NeZero P := ⟨hP⟩
      ((l5ScheduleR3 n NM).map fun k =>
        E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
          od.elim 0 fun d =>
            ((l5RetLeft cfg wt P bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ) +
            ((l5RetRight cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ))).sum /
        (capR3 n : ℝ)
  let pairPart : ℕ → ℝ := fun P =>
    if hP : P = 0 then 0
    else
      haveI : NeZero P := ⟨hP⟩
      ((l5ScheduleR3 n NM).map fun k =>
        E (l5DrawTrial (w := w) P m (m1Layer cfg m k) (n ^ 2)) (fun od =>
          od.elim 0 fun d =>
            ((l5CollPairs cfg wt P t bp m k (shiftSub n m (bpMIdx n m wt) d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)).card : ℝ))).sum /
        (capR3 n : ℝ)
  have hcost_eq : ∀ P ∈ primeSet (Liu5.L0R3 n) k0,
      ∀ (hP : NeZero P),
        E (seqL (w := w) (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfg m k) (n ^ 2))
          (fun ds => (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ)) / (capR3 n : ℝ) =
        retPart P + pairPart P := by
    intro P hPm hP
    have hP0 : P ≠ 0 := hP.out
    simp only [retPart, pairPart, dif_neg hP0, ← add_div]
    congr 1
    have hsum_cast : ∀ ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ)),
        (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) =
          (ds.map fun x => (l5TrialCost cfg wt P t bp m (bpMIdx n m wt) x.1 x.2 : ℝ)).sum := by
      intro ds; unfold l5TotalCost; rw [Nat.cast_list_sum, List.map_map]; rfl
    simp_rw [hsum_cast]
    rw [E_seqL_sum _ _ (fun k od => (l5TrialCost cfg wt P t bp m (bpMIdx n m wt) k od : ℝ))]
    have hadd_map : ∀ L : List ℕ, ∀ f g : ℕ → ℝ, (L.map fun k => f k + g k).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g; induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [← hadd_map]; congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [← E_add]; congr 1; funext od
    cases od with
    | none => simp [l5TrialCost]
    | some d => rcases d with ⟨S, a0, s0⟩; simp only [l5TrialCost, Option.elim, Nat.cast_add]
  have hpt : ∀ P ∈ primeSet (Liu5.L0R3 n) k0,
      E (l5StageProg cfg (w := w) P m (n ^ 2) (l5ScheduleR3 n NM) (eval P))
        (fun S => if S = aliasClasses wt P t bp then (0 : ℝ) else 1) ≤
      (if GoodPrime wt bp.M (sR4 m) P then (0 : ℝ) else 1) + U_miss_R3 n + retPart P + pairPart P := by
    intro P hPm
    have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    haveI : NeZero P := ⟨hP0⟩
    by_cases hGood : GoodPrime wt bp.M (sR4 m) P
    · rw [if_pos hGood, zero_add]
      obtain ⟨hsound, hcomp⟩ := heval P inferInstance hPm
      unfold l5StageProg; rw [E_bind]; simp only [E_ret]
      set A := aliasClasses wt P t bp
      have hdecomp : ∀ ds,
          (if eval P ds = A then (0 : ℝ) else 1) ≤
            (∑ cl ∈ A, if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) +
            (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ) := fun ds =>
        l5_err_decomp_aux A (eval P ds) ds (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds) (capR3 n)
          hcap_pos (fun cl x => clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2) (hsound ds)
          (fun hcap cl _ ⟨x, hx, hhit⟩ => by
            rw [clHitPred_def] at hhit
            cases hx2 : x.2 with
            | none => simp [hx2] at hhit
            | some d => rcases d with ⟨S, a0, s0⟩; simp only [hx2] at hhit; exact hcomp ds hcap x hx S a0 s0 hx2 hhit)
      set prog := seqL (w := w) (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfg m k) (n ^ 2)
      have hE_le : E prog (fun ds => if eval P ds = A then (0 : ℝ) else 1) ≤
          (∑ cl ∈ A, E prog (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0)) +
          (retPart P + pairPart P) := by
        have h1 : E prog (fun ds => if eval P ds = A then (0 : ℝ) else 1) ≤
            E prog (fun ds =>
              (∑ cl ∈ A, if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) +
              (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ)) := E_mono prog hdecomp
        have h2 : E prog (fun ds =>
              (∑ cl ∈ A, if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) +
              (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ)) =
            E prog (fun ds => ∑ cl ∈ A, if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) +
            E prog (fun ds => (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ)) := E_add prog _ _
        have h3 : E prog (fun ds => ∑ cl ∈ A, if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) =
            ∑ cl ∈ A, E prog (fun ds => if ∀ x ∈ ds, ¬ clHitPred cfg wt P t bp m (bpMIdx n m wt) cl x.1 x.2 then (1 : ℝ) else 0) :=
          E_sum A prog _
        have h4 : E prog (fun ds => (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ)) =
            retPart P + pairPart P := by
          have hdiv : (fun ds => (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ) / (capR3 n : ℝ)) =
              (fun ds => (capR3 n : ℝ)⁻¹ * (l5TotalCost cfg wt P t bp m (bpMIdx n m wt) ds : ℝ)) := by
            funext ds; rw [div_eq_inv_mul]
          rw [hdiv, E_smul, ← div_eq_inv_mul]
          exact hcost_eq P hPm inferInstance
        linarith
      have hmiss := l5Miss_R3_le (w := w) hn k0 hPm hwm (hwP P hPm) wt t hNM_lo hGood
      linarith
    · rw [if_neg hGood]
      have h1 : E (l5StageProg cfg (w := w) P m (n ^ 2) (l5ScheduleR3 n NM) (eval P))
            (fun S => if S = aliasClasses wt P t bp then (0 : ℝ) else 1) ≤ 1 :=
        (E_mono _ fun _ => by split_ifs <;> norm_num).trans (le_of_eq (E_const _ 1))
      have h2 : (0 : ℝ) ≤ U_miss_R3 n := by unfold U_miss_R3; positivity
      have h3 : (0 : ℝ) ≤ retPart P + pairPart P := by
        rw [← hcost_eq P hPm inferInstance]; exact div_nonneg (E_nonneg _ fun _ => Nat.cast_nonneg _) hcap_pos.le
      linarith
  have hT1 := l5BadPrime_R3_le hn k0 B hk0 hBmax wt t hBt
  have hT3 : avg (primeSet (Liu5.L0R3 n) k0) retPart ≤ U_ret_R3 n := by
    refine (avg_le_avg' _ _ _ fun P hPm => ?_).trans (le_of_eq (avg_const' _ hneP _))
    have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    haveI : NeZero P := ⟨hP0⟩
    simp only [retPart, dif_neg hP0]
    exact l5Retained_R3_le (w := w) hn k0 hPm hwm (hwP P hPm) wt t hNM_lo
  have hT4 := l5Pairs_R3_le (w := w) hn k0 B hk0 hBmax hwm hwP wt t hBt hNM_lo
  have havg := (avg_le_avg' _ _ _ hpt).trans (le_of_eq (by
    rw [avg_add', avg_add', avg_add', avg_const' _ hneP]))
  unfold UES_R3
  linarith

/-! ## 4. Ring-generic & phase-modulus-generic checksum verdict (zero carry loop) -/

/-- Complex weight of an alias class `(u, v, z, b)` with phase modulus `Q`:
`Φ_A(u) * Φ_B(v) * ee (φ(z) + φ(b))`. -/
noncomputable def aliasClassCWeight {n Q : ℕ} [NeZero Q] (c : Fin n → ℤ) (φ : Fin n → ZMod Q)
    (bp : BlockPart n) (cl : AliasCl n) : ℂ :=
  (∑ I ∈ bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1), ee (∑ i ∈ I, φ i)) *
  (∑ J ∈ bp.B.powerset.filter (fun J => ∑ i ∈ J, c i = cl.2.1), ee (∑ i ∈ J, φ i)) *
  ee ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i))

/-- Ring-generic decision rule spec over deduplicated `Finset (AliasCl n)` for phase modulus `Q`. -/
def L5DecSpec {n Q : ℕ} [NeZero Q] (c : Fin n → ℤ) (bp : BlockPart n)
    (dec : (Fin n → ZMod Q) → ℂ → Finset (AliasCl n) → Bool) : Prop :=
  ∀ φ z A,
    (3 / 4 ≤ ‖z - ∑ cl ∈ A, aliasClassCWeight c φ bp cl‖ → dec φ z A = true) ∧
    (‖z - ∑ cl ∈ A, aliasClassCWeight c φ bp cl‖ ≤ 1 / 4 → dec φ z A = false)

/-- Phase sum with separate subset-sum modulus `P` and phase modulus `Q`:
`VcQ P Q c t φ = ∑_{(∑ c_i) % P = t % P} ee (∑ φ_i)`. -/
noncomputable def VcQ {n : ℕ} (P Q : ℕ) [NeZero P] [NeZero Q] (c : Fin n → ℤ) (t : ℤ)
    (φ : Fin n → ZMod Q) : ℂ :=
  ∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P), ee (∑ i ∈ I, φ i)

/-- Exact equivalence between `Harmonic.SPhi n P c t φ` and `VcQ P (Qmod n) c t φ`. -/
theorem SPhi_eq_VcQ {n P : ℕ} [NeZero P] (c : Fin n → ℤ) (t : ℤ) (φ : Fin n → ZMod (Qmod n)) :
    SPhi n P c t φ = VcQ P (Qmod n) c t φ := by
  unfold SPhi VcQ
  refine sum_congr rfl fun I _ => ?_
  have hee_cis : ∀ x : ZMod (Qmod n), ee x = cis1 ((x.val : ℝ) / (Qmod n : ℝ)) := fun x => by
    unfold ee cis1
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1; push_cast; ring
  have hsum_cis : ∀ S : Finset (Fin n),
      cis1 ((∑ i ∈ S, ((φ i).val : ℝ)) / (Qmod n : ℝ)) = ee (∑ i ∈ S, φ i) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [cis1, ee_zero]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, add_div, cis1_add, ih, ee_add, ← hee_cis (φ a)]
  exact hsum_cis I

/-- Sum of `aliasClassCWeight` over `aliasClasses c P t bp` equals the sum of `ee (φ I)` over
all alias subsets `I ⊆ Fin n` (for arbitrary phase modulus `Q` independent of `P`). -/
theorem sum_aliasClassCWeight_eq {n P Q : ℕ} [NeZero P] [NeZero Q] (c : Fin n → ℤ) (t : ℤ)
    (φ : Fin n → ZMod Q) (bp : BlockPart n) :
    ∑ cl ∈ aliasClasses c P t bp, aliasClassCWeight c φ bp cl =
      ∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t),
        ee (∑ i ∈ I, φ i) := by
  have h := sum_aliasSets_eq_sum_aliasClasses (R := ℂ) c P t bp (fun i => ee (φ i))
  have hset : aliasSets c P t =
      univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t) := by
    ext I
    simp only [aliasSets, IsAliasMod, mem_filter, mem_univ, true_and]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  have hlhs : ∑ I ∈ aliasSets c P t, (∏ i ∈ I, ee (φ i)) =
      ∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t),
        ee (∑ i ∈ I, φ i) := by
    rw [hset]; refine sum_congr rfl fun I _ => (ee_sum I φ).symm
  rw [← hlhs, h]
  refine sum_congr rfl fun cl _ => ?_
  unfold aliasClassCWeight dictWeight
  simp only [← ee_sum, ee_add, mul_assoc]

/-- Exact split of `VcQ` into true solutions (`∑ c_i = t`) and alias solutions (`∑ c_i ≡ t (mod P), ≠ t`). -/
theorem VcQ_split {n P Q : ℕ} [NeZero P] [NeZero Q] (c : Fin n → ℤ) (t : ℤ) (φ : Fin n → ZMod Q) :
    VcQ P Q c t φ =
      (∑ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t), ee (∑ i ∈ I, φ i)) +
      (∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t),
        ee (∑ i ∈ I, φ i)) := by
  unfold VcQ
  have hdisj : Disjoint
      (univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t))
      (univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t)) := by
    rw [disjoint_left]; intro I h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.2 h1
  have hunion :
      (univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t)) ∪
      (univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t)) =
      univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P) := by
    ext I; simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨h, _⟩)
      · rw [h]
      · exact h
    · intro h; by_cases heq : ∑ i ∈ I, c i = t
      · exact Or.inl heq
      · exact Or.inr ⟨h, heq⟩
  rw [← sum_union hdisj, hunion]

/-- Verdict soundness for Liu §5 with separate subset-sum modulus `P` and phase modulus `Q`. -/
theorem l5Verdict_sound {n P Q : ℕ} [NeZero P] [NeZero Q] (c : Fin n → ℤ) (t : ℤ) (bp : BlockPart n)
    (dec : (Fin n → ZMod Q) → ℂ → Finset (AliasCl n) → Bool) (hdec : L5DecSpec c bp dec)
    (φ : Fin n → ZMod Q) (z : ℂ) (hz : ‖z - VcQ P Q c t φ‖ < 1 / 4) :
    TGood c t (dec φ z (aliasClasses c P t bp)) := by
  set A := aliasClasses c P t bp
  set Ex := univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t)
  set W := z - ∑ cl ∈ A, aliasClassCWeight c φ bp cl
  have hW : W - ∑ I ∈ Ex, ee (∑ i ∈ I, φ i) = z - VcQ P Q c t φ := by
    rw [VcQ_split c t φ, ← sum_aliasClassCWeight_eq c t φ bp]; dsimp only [W]; ring
  constructor
  · intro hd
    by_contra hno; push Not at hno
    have hE : Ex = ∅ := by
      ext I; simp only [Ex, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; exact hno I
    rw [hE, sum_empty, sub_zero] at hW
    have hle : ‖W‖ ≤ 1 / 4 := by rw [hW]; exact hz.le
    rw [(hdec φ z A).2 hle] at hd; exact Bool.noConfusion hd
  · rintro ⟨I0, hI0, huniq⟩
    have hE : Ex = {I0} := by
      ext I; simp only [Ex, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨huniq I, fun h => h ▸ hI0⟩
    rw [hE, sum_singleton] at hW
    apply (hdec φ z A).1
    have h1 : ‖ee (∑ i ∈ I0, φ i)‖ - ‖W - ee (∑ i ∈ I0, φ i)‖ ≤ ‖W‖ := by
      have := norm_sub_norm_le (ee (∑ i ∈ I0, φ i)) (ee (∑ i ∈ I0, φ i) - W)
      have e2 : ee (∑ i ∈ I0, φ i) - (ee (∑ i ∈ I0, φ i) - W) = W := by ring
      rw [e2, norm_sub_rev] at this; linarith
    rw [ee_norm, hW] at h1
    linarith

/-- One carry-free Liu §5 target run: harmonic checksum `chk`, single Liu §5 stage `st`, verdict `dec`. -/
def l5TargetRun {w n : ℕ} {Φ : Type} {Q : ℕ} [NeZero Q]
    (chk : Prog (BitVec w) (Option (Φ × ℂ))) (st : Prog (BitVec w) (Finset (AliasCl n)))
    (toφ : Φ → Fin n → ZMod Q) (dec : (Fin n → ZMod Q) → ℂ → Finset (AliasCl n) → Bool) :
    Prog (BitVec w) Bool :=
  Prog.bind chk fun oc => Prog.bind st fun A => ret (oc.elim false fun r => dec (toφ r.1) r.2 A)

open Classical in
/-- Single-target error bound for `l5TargetRun` with separate `(P, Q)`: `≤ eC + eS`. -/
theorem l5TargetRun_err {w n : ℕ} {Φ : Type} {P Q : ℕ} [NeZero P] [NeZero Q]
    (c : Fin n → ℤ) (t : ℤ) (bp : BlockPart n)
    (dec : (Fin n → ZMod Q) → ℂ → Finset (AliasCl n) → Bool) (hdec : L5DecSpec c bp dec)
    (chk : Prog (BitVec w) (Option (Φ × ℂ))) (st : Prog (BitVec w) (Finset (AliasCl n)))
    (toφ : Φ → Fin n → ZMod Q)
    (eC : ℝ) (hC : E chk (fun o => o.elim 1 (fun r =>
        if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then 0 else 1)) ≤ eC)
    (eS : ℝ) (hS : E st (fun A => if A = aliasClasses c P t bp then (0 : ℝ) else 1) ≤ eS) :
    E (l5TargetRun chk st toφ dec) (fun v => if TGood c t v then (0 : ℝ) else 1) ≤ eC + eS := by
  unfold l5TargetRun
  rw [E_bind]
  set bC : Option (Φ × ℂ) → ℝ := fun o => o.elim 1 (fun r =>
    if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then 0 else 1)
  have hstep : ∀ oc, E (Prog.bind st fun A => ret (oc.elim false fun r => dec (toφ r.1) r.2 A))
      (fun v => if TGood c t v then (0 : ℝ) else 1) ≤ bC oc + eS := by
    intro oc
    cases oc with
    | none =>
      rw [E_bind]; simp only [E_ret]
      have h1 : E st (fun _ => if TGood c t false then (0 : ℝ) else 1) ≤ 1 := by
        rw [E_const]; split_ifs <;> norm_num
      have h2 : 0 ≤ eS := le_trans (E_nonneg _ fun _ => by split_ifs <;> norm_num) hS
      change E st (fun _ => if TGood c t false then (0 : ℝ) else 1) ≤ 1 + eS
      linarith
    | some r =>
      rw [E_bind]; simp only [E_ret]
      change E st (fun A => if TGood c t (dec (toφ r.1) r.2 A) then (0 : ℝ) else 1) ≤
        (if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then (0 : ℝ) else 1) + eS
      have hpt : ∀ A, (if TGood c t (dec (toφ r.1) r.2 A) then (0 : ℝ) else 1) ≤
          (if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then (0 : ℝ) else 1) +
          (if A = aliasClasses c P t bp then (0 : ℝ) else 1) := by
        intro A
        by_cases hA : A = aliasClasses c P t bp
        · simp only [hA, ↓reduceIte, add_zero]
          by_cases hz : ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4
          · simp only [hz, ↓reduceIte, l5Verdict_sound c t bp dec hdec (toφ r.1) r.2 hz]; exact le_rfl
          · simp only [hz, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hA, ↓reduceIte]
          have h1 : (if TGood c t (dec (toφ r.1) r.2 A) then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then 0 else 1 := by
            split_ifs <;> norm_num
          linarith
      calc E st (fun A => if TGood c t (dec (toφ r.1) r.2 A) then (0 : ℝ) else 1)
          ≤ E st (fun A => (if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then (0 : ℝ) else 1) +
              (if A = aliasClasses c P t bp then (0 : ℝ) else 1)) := E_mono _ hpt
        _ = (if ‖r.2 - VcQ P Q c t (toφ r.1)‖ < 1 / 4 then (0 : ℝ) else 1) +
              E st (fun A => if A = aliasClasses c P t bp then (0 : ℝ) else 1) := by rw [E_add, E_const]
        _ ≤ _ := add_le_add le_rfl hS
  calc _ ≤ E chk (fun oc => bC oc + eS) := E_mono _ hstep
    _ = E chk bC + eS := by rw [E_add, E_const]
    _ ≤ eC + eS := add_le_add hC le_rfl

end SS.Fast.Liu5

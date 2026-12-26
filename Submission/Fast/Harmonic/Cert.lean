import Submission.Fast.Harmonic.FourierCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Zero-Gamma Witnessed Integer-Interval Certificate for `LM08-R5` (`9647019 / 20000000 = 0.48235095`)

Uses flat literal `ℕ` witness lists (`LnWit`, `SWit`, `RegCert`) verified in $O(1)$-depth kernel reduction
via `decide +kernel` at fixed scale `CS = 10^12`:

1. `LnWit` / `checkLn`: 13-term `artanh` series (`Real.hasSum_log_sub_log_of_abs_lt_one`) enclosing
   `Real.log (p / q)` on `[1, 2]` to `< 2e-11`, giving `logb 2` and `2^x` brackets for all Pillar A
   and 14-regime Pillar B constants (zero legacy `Score.Pow` dependency!).
2. `SWit` / `checkS`: 40-term Fourier recurrence `uSeq` + 3-step alternating midpoint telescoping
   (`FourierCore.S_telescoping_bounds`) enclosing `S(a/2)` and `CA a = a - log_2 S(a/2)` to `< 4e-8`
   (zero Gamma/Beta/Legendre/Euler-`E_j`!).
3. Certified Pillar A inequalities (`cert_moment_neg`, `cert_vStar_bounds`, `cert_lem31`,
   `cert_sketch_sparse`, `cert_TR3_lt_out`) and exact `r0R3` entropy/log witnesses for the
   zero-regime asymmetric `dp`-balanced Pillar B join at `μ = 1/3`.
-/

open Finset Real

namespace SS.Fast.Harmonic

/-! ## 1. Fixed Scale `CS = 10^12` & Elementary Division Lemmas -/

/-- Fixed scale `CS = 10^12`. -/
abbrev CS : ℕ := 1000000000000
abbrev CSS : ℕ := 1000000000000000

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_le_nat_cdiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have h : a ≤ (a + b - 1) / b * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hmod
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h

/-! ## 2. Exact `artanh` Series Bounds & Flat Witnessed `checkLn` -/

/-- Exact truncated `artanh` bounds for `Real.log x` (`1 ≤ x ≤ 2`, `y = (x - 1) / (x + 1)`). -/
theorem log_artanh_bounds {x : ℝ} (hx1 : 1 ≤ x) (_hx2 : x ≤ 2) (K : ℕ) :
    let y := (x - 1) / (x + 1)
    (∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) ≤ Real.log x ∧
    Real.log x ≤ (∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) +
      2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
  intro y
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy_lt : y < 1 := by dsimp only [y]; rw [div_lt_one (by linarith)]; linarith
  have hy_abs : |y| < 1 := by rwa [abs_of_nonneg hy0]
  have hlog_eq : Real.log (1 + y) - Real.log (1 - y) = Real.log x := by
    have h1p : 1 + y = 2 * x / (x + 1) := by dsimp only [y]; field_simp [show x + 1 ≠ 0 by linarith]; ring
    have h1m : 1 - y = 2 / (x + 1) := by dsimp only [y]; field_simp [show x + 1 ≠ 0 by linarith]; ring
    rw [← Real.log_div (by rw [h1p]; positivity) (by rw [h1m]; positivity), h1p, h1m]
    congr 1; field_simp [show x + 1 ≠ 0 by linarith]
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one hy_abs
  rw [hlog_eq] at hsum
  have hsum' : HasSum (fun k : ℕ => 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) (Real.log x) := by
    convert hsum using 1; funext k; push_cast; rfl
  have hsplit := hsum'.summable.sum_add_tsum_nat_add K
  rw [hsum'.tsum_eq] at hsplit
  have hterm_nn : ∀ k : ℕ, 0 ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have htail_nn : 0 ≤ ∑' k : ℕ, 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + K) + 1) :=
      tsum_nonneg fun k => hterm_nn (k + K)
    linarith
  · have hy2_lt : y ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun k : ℕ => (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg y) hy2_lt).mul_left _
    have htail_le : (∑' k : ℕ, 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + K) + 1)) ≤
        ∑' k : ℕ, (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff K).mpr hsum'.summable) hgeom
      have hpow : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hden : ((2 * K + 1 : ℕ) : ℝ) ≤ ((2 * (k + K) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * K + 1 ≤ 2 * (k + K) + 1 by omega)
      rw [hpow]
      have h1 : 1 / ((2 * (k + K) + 1 : ℕ) : ℝ) ≤ 1 / ((2 * K + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k)
      calc 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
          ≤ 2 * (1 / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := hmul2
        _ = 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ) * (y ^ 2) ^ k := by ring
    have hgeom_val : (∑' k : ℕ, (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k) =
        2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg y) hy2_lt]
      field_simp [show ((2 * K + 1 : ℕ) : ℝ) ≠ 0 by positivity, show 1 - y ^ 2 ≠ 0 by linarith]
    linarith

/-- Flat witness record certifying `sLo / CS ≤ Real.log (p / q) ≤ sHi / CS`. -/
structure LnWit where
  p : ℕ
  q : ℕ
  yLo : ℕ
  yHi : ℕ
  y2Lo : ℕ
  y2Hi : ℕ
  sLo : ℕ
  sHi : ℕ
  pws : List (ℕ × ℕ)

def checkPws (y2Lo y2Hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [_] => true
  | (l0, h0) :: (l1, h1) :: rest =>
    decide (l1 * CS ≤ l0 * y2Lo) &&
    decide (h0 * y2Hi ≤ h1 * CS) &&
    checkPws y2Lo y2Hi ((l1, h1) :: rest)

def sumPwsLo (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | (l, _) :: rest => (2 * l) / (2 * k + 1) + sumPwsLo (k + 1) rest

def sumPwsHi (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | (_, h) :: rest => (2 * h + 2 * k) / (2 * k + 1) + sumPwsHi (k + 1) rest

def lastHi : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(_, h)] => h
  | _ :: rest => lastHi rest

def checkLn (w : LnWit) : Bool :=
  match w.pws with
  | [] => false
  | (l0, h0) :: _ =>
    let K := w.pws.length - 1
    let den := (2 * K + 1) * (CS - w.y2Hi)
    decide (0 < w.q) &&
    decide (w.q ≤ w.p) &&
    decide (w.p ≤ 2 * w.q) &&
    decide (w.yLo * (w.p + w.q) ≤ CS * (w.p - w.q)) &&
    decide (CS * (w.p - w.q) ≤ w.yHi * (w.p + w.q)) &&
    decide (w.y2Lo * CS ≤ w.yLo * w.yLo) &&
    decide (w.yHi * w.yHi ≤ w.y2Hi * CS) &&
    decide (w.y2Hi < CS) &&
    decide (l0 ≤ w.yLo) &&
    decide (w.yHi ≤ h0) &&
    checkPws w.y2Lo w.y2Hi w.pws &&
    decide (w.sLo ≤ sumPwsLo 0 w.pws) &&
    decide (sumPwsHi 0 w.pws + (2 * lastHi w.pws * CS + den - 1) / den ≤ w.sHi)

private lemma checkPws_sound {y : ℝ} (hy0 : 0 ≤ y) {y2Lo y2Hi : ℕ}
    (hy2L : (y2Lo : ℝ) / CS ≤ y ^ 2) (hy2H : y ^ 2 ≤ (y2Hi : ℝ) / CS) :
    ∀ (pws : List (ℕ × ℕ)) (k : ℕ),
      checkPws y2Lo y2Hi pws = true →
      (∀ l0 h0, pws.head? = some (l0, h0) →
        (l0 : ℝ) / CS ≤ y ^ (2 * k + 1) ∧ y ^ (2 * k + 1) ≤ (h0 : ℝ) / CS) →
      (sumPwsLo k pws : ℝ) / CS ≤
        (∑ j ∈ range (pws.length - 1), 2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) ∧
      (∑ j ∈ range (pws.length - 1), 2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) ≤
        (sumPwsHi k pws : ℝ) / CS ∧
      y ^ (2 * (k + (pws.length - 1)) + 1) ≤ (lastHi pws : ℝ) / CS
  | [], _, hchk, _ => by simp [checkPws] at hchk
  | [(l0, h0)], k, _, hhd => by
    have h0 := hhd l0 h0 rfl
    simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, sumPwsLo, sumPwsHi,
      lastHi, Nat.cast_zero, zero_div, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, h0.2⟩
  | (l0, h0) :: (l1, h1) :: rest, k, hchk, hhd => by
    have hCS : (0 : ℝ) < CS := by norm_num
    simp only [checkPws, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hl1_le, hh1_ge⟩, hchk_rest⟩ := hchk
    obtain ⟨hl0, hh0⟩ := hhd l0 h0 rfl
    have hl1 : (l1 : ℝ) / CS ≤ y ^ (2 * (k + 1) + 1) := by
      have hpow : y ^ (2 * (k + 1) + 1) = y ^ (2 * k + 1) * y ^ 2 := by
        rw [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
      have hR : (l1 : ℝ) * CS ≤ (l0 : ℝ) * y2Lo := by exact_mod_cast hl1_le
      rw [hpow]
      calc (l1 : ℝ) / CS ≤ ((l0 : ℝ) / CS) * ((y2Lo : ℝ) / CS) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hCS)]; nlinarith
        _ ≤ y ^ (2 * k + 1) * y ^ 2 := mul_le_mul hl0 hy2L (by positivity) (pow_nonneg hy0 _)
    have hh1 : y ^ (2 * (k + 1) + 1) ≤ (h1 : ℝ) / CS := by
      have hpow : y ^ (2 * (k + 1) + 1) = y ^ (2 * k + 1) * y ^ 2 := by
        rw [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
      have hR : (h0 : ℝ) * y2Hi ≤ (h1 : ℝ) * CS := by exact_mod_cast hh1_ge
      rw [hpow]
      calc y ^ (2 * k + 1) * y ^ 2 ≤ ((h0 : ℝ) / CS) * ((y2Hi : ℝ) / CS) :=
            mul_le_mul hh0 hy2H (sq_nonneg y) (by positivity)
        _ ≤ (h1 : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hCS) hCS]; nlinarith
    have ih := checkPws_sound hy0 hy2L hy2H ((l1, h1) :: rest) (k + 1) hchk_rest fun a b hab => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩; exact ⟨hl1, hh1⟩
    have hlen : ((l0, h0) :: (l1, h1) :: rest).length - 1 = (((l1, h1) :: rest).length - 1) + 1 := by
      simp
    have hsum_split :
        (∑ j ∈ range (((l1, h1) :: rest).length - 1 + 1),
          2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) =
        2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) +
        (∑ j ∈ range (((l1, h1) :: rest).length - 1),
          2 * (1 / ((2 * (k + 1 + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + 1 + j) + 1)) := by
      rw [sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1; refine sum_congr rfl fun j _ => ?_
      have heq : k + (j + 1) = k + 1 + j := by omega
      rw [heq]
    have hd : 0 < 2 * k + 1 := by omega
    rw [hlen, hsum_split]
    refine ⟨?_, ?_, ?_⟩
    · have hslo : (sumPwsLo k ((l0, h0) :: (l1, h1) :: rest) : ℝ) / CS =
          (((2 * l0) / (2 * k + 1) : ℕ) : ℝ) / CS + (sumPwsLo (k + 1) ((l1, h1) :: rest) : ℝ) / CS := by
        change (((2 * l0) / (2 * k + 1) + sumPwsLo (k + 1) ((l1, h1) :: rest) : ℕ) : ℝ) / CS = _
        rw [Nat.cast_add, add_div]
      rw [hslo]
      refine add_le_add ?_ ih.1
      have hdiv := nat_div_le_real (2 * l0) (2 * k + 1) hd
      calc (((2 * l0) / (2 * k + 1) : ℕ) : ℝ) / CS
          ≤ (((2 * l0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / CS := div_le_div_of_nonneg_right hdiv hCS.le
        _ = 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((l0 : ℝ) / CS) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; ring
        _ ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_left hl0 (by positivity)
    · have hshi : (sumPwsHi k ((l0, h0) :: (l1, h1) :: rest) : ℝ) / CS =
          (((2 * h0 + 2 * k) / (2 * k + 1) : ℕ) : ℝ) / CS + (sumPwsHi (k + 1) ((l1, h1) :: rest) : ℝ) / CS := by
        change (((2 * h0 + 2 * k) / (2 * k + 1) + sumPwsHi (k + 1) ((l1, h1) :: rest) : ℕ) : ℝ) / CS = _
        rw [Nat.cast_add, add_div]
      rw [hshi]
      refine add_le_add ?_ ih.2.1
      have hdiv := real_le_nat_cdiv (2 * h0) (2 * k + 1) hd
      have hsub_eq : 2 * h0 + (2 * k + 1) - 1 = 2 * h0 + 2 * k := by omega
      rw [hsub_eq] at hdiv
      calc 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)
          ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((h0 : ℝ) / CS) :=
            mul_le_mul_of_nonneg_left hh0 (by positivity)
        _ = (((2 * h0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / CS := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; ring
        _ ≤ (((2 * h0 + 2 * k) / (2 * k + 1) : ℕ) : ℝ) / CS := div_le_div_of_nonneg_right hdiv hCS.le
    · have hexp : k + ((((l1, h1) :: rest).length - 1) + 1) = k + 1 + (((l1, h1) :: rest).length - 1) := by omega
      rw [hexp]; exact ih.2.2

theorem checkLn_sound (w : LnWit) (hchk : checkLn w = true) :
    (w.sLo : ℝ) / CS ≤ Real.log ((w.p : ℝ) / w.q) ∧
    Real.log ((w.p : ℝ) / w.q) ≤ (w.sHi : ℝ) / CS := by
  have hCS : (0 : ℝ) < CS := by norm_num
  cases hpws : w.pws with
  | nil => simp [checkLn, hpws] at hchk
  | cons hd tl =>
    rcases hd with ⟨l0, h0⟩
    simp only [checkLn, hpws, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hlo⟩, hhi⟩, hyLo_le⟩, hyHi_ge⟩, hy2Lo_le⟩, hy2Hi_ge⟩, hy2Hi_lt⟩, hl0_le⟩, hh0_ge⟩, hcp⟩, hsLo_le⟩, hsHi_ge⟩ := hchk
    have hqR : (0 : ℝ) < w.q := by exact_mod_cast hq
    have hx1 : (1 : ℝ) ≤ (w.p : ℝ) / w.q := by rw [one_le_div hqR]; exact_mod_cast hlo
    have hx2 : (w.p : ℝ) / w.q ≤ 2 := by rw [div_le_iff₀ hqR]; exact_mod_cast hhi
    set y : ℝ := ((w.p : ℝ) / w.q - 1) / ((w.p : ℝ) / w.q + 1)
    have hy_eq : y = ((w.p - w.q : ℕ) : ℝ) / ((w.p + w.q : ℕ) : ℝ) := by
      dsimp only [y]; rw [Nat.cast_sub hlo, Nat.cast_add]
      field_simp [hqR.ne', show (w.p : ℝ) + w.q ≠ 0 by positivity]
    have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
    have hpq_pos : (0 : ℝ) < ((w.p + w.q : ℕ) : ℝ) := by exact_mod_cast (show 0 < w.p + w.q by omega)
    have hyL : (w.yLo : ℝ) / CS ≤ y := by
      rw [hy_eq, div_le_div_iff₀ hCS hpq_pos]
      have hR : (w.yLo : ℝ) * ((w.p + w.q : ℕ) : ℝ) ≤ (CS : ℝ) * ((w.p - w.q : ℕ) : ℝ) := by exact_mod_cast hyLo_le
      linarith
    have hyH : y ≤ (w.yHi : ℝ) / CS := by
      rw [hy_eq, div_le_div_iff₀ hpq_pos hCS]
      have hR : (CS : ℝ) * ((w.p - w.q : ℕ) : ℝ) ≤ (w.yHi : ℝ) * ((w.p + w.q : ℕ) : ℝ) := by exact_mod_cast hyHi_ge
      linarith
    have hy2L : (w.y2Lo : ℝ) / CS ≤ y ^ 2 := by
      have hR : (w.y2Lo : ℝ) * CS ≤ (w.yLo : ℝ) * w.yLo := by exact_mod_cast hy2Lo_le
      calc (w.y2Lo : ℝ) / CS ≤ ((w.yLo : ℝ) / CS) * ((w.yLo : ℝ) / CS) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hCS)]; nlinarith
        _ ≤ y * y := mul_le_mul hyL hyL (by positivity) hy0
        _ = y ^ 2 := by ring
    have hy2H : y ^ 2 ≤ (w.y2Hi : ℝ) / CS := by
      have hR : (w.yHi : ℝ) * w.yHi ≤ (w.y2Hi : ℝ) * CS := by exact_mod_cast hy2Hi_ge
      calc y ^ 2 = y * y := by ring
        _ ≤ ((w.yHi : ℝ) / CS) * ((w.yHi : ℝ) / CS) := mul_le_mul hyH hyH hy0 (by positivity)
        _ ≤ (w.y2Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hCS) hCS]; nlinarith
    have hp := checkPws_sound hy0 hy2L hy2H ((l0, h0) :: tl) 0 hcp fun a b hab => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · calc (l0 : ℝ) / CS ≤ (w.yLo : ℝ) / CS := div_le_div_of_nonneg_right (by exact_mod_cast hl0_le) hCS.le
          _ ≤ y ^ 1 := by simpa using hyL
      · calc y ^ 1 ≤ (w.yHi : ℝ) / CS := by simpa using hyH
          _ ≤ (h0 : ℝ) / CS := div_le_div_of_nonneg_right (by exact_mod_cast hh0_ge) hCS.le
    set K := ((l0, h0) :: tl).length - 1
    have hart := log_artanh_bounds hx1 hx2 K
    constructor
    · have h1 : (w.sLo : ℝ) / CS ≤ (sumPwsLo 0 ((l0, h0) :: tl) : ℝ) / CS :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsLo_le) hCS.le
      have h2 : (sumPwsLo 0 ((l0, h0) :: tl) : ℝ) / CS ≤
          ∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) := by simpa using hp.1
      exact h1.trans (h2.trans (by simpa using hart.1))
    · set den := (2 * K + 1) * (CS - w.y2Hi)
      have hden_pos : 0 < den := Nat.mul_pos (by omega) (by omega)
      have h1my_pos : (0 : ℝ) < ((CS - w.y2Hi : ℕ) : ℝ) / CS := by
        have : 0 < CS - w.y2Hi := by omega
        positivity
      have h1my_le : ((CS - w.y2Hi : ℕ) : ℝ) / CS ≤ 1 - y ^ 2 := by
        rw [Nat.cast_sub hy2Hi_lt.le, sub_div, div_self hCS.ne']; linarith
      have hrem : 2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤
          (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ) / CS := by
        have hdiv := real_le_nat_cdiv (2 * lastHi ((l0, h0) :: tl) * CS) den hden_pos
        have h2K_pos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
        have hnum_nn : (0 : ℝ) ≤ 2 * ((lastHi ((l0, h0) :: tl) : ℝ) / CS) := by positivity
        calc 2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2))
            ≤ 2 * ((lastHi ((l0, h0) :: tl) : ℝ) / CS) / (((2 * K + 1 : ℕ) : ℝ) * (((CS - w.y2Hi : ℕ) : ℝ) / CS)) := by
              refine div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_left (by simpa using hp.2.2) (by norm_num))
                (mul_pos h2K_pos h1my_pos) (mul_le_mul_of_nonneg_left h1my_le h2K_pos.le)
          _ = (((2 * lastHi ((l0, h0) :: tl) * CS : ℕ) : ℝ) / (den : ℝ)) / CS := by
              dsimp only [den]; push_cast
              field_simp [hCS.ne', show ((2 * K + 1 : ℕ) : ℝ) ≠ 0 by positivity,
                show ((CS - w.y2Hi : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show 0 < CS - w.y2Hi by omega).ne']
          _ ≤ (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ) / CS :=
              div_le_div_of_nonneg_right hdiv hCS.le
      have hsum_le : ((sumPwsHi 0 ((l0, h0) :: tl) : ℝ) +
            (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ)) / CS ≤ (w.sHi : ℝ) / CS := by
        rw [← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsHi_ge) hCS.le
      rw [add_div] at hsum_le
      exact (hart.2.trans (add_le_add (by simpa using hp.2.1) hrem)).trans hsum_le

/-! ## 3. Flat Witnessed Zero-Gamma Fourier Sum `checkS` (`N = 40`) -/

/-- Flat witness record certifying `sLo / CS ≤ S(bN/bD) ≤ sHi / CS` at `N = 40`. -/
structure SWit where
  bN : ℕ
  bD : ℕ
  d1Lo : ℕ
  d1Hi : ℕ
  d2Lo : ℕ
  d2Hi : ℕ
  d3Hi : ℕ
  sLo : ℕ
  sHi : ℕ
  us : List (ℕ × ℕ)

def checkUs (bN bD : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | _, [_] => true
  | j, (l0, h0) :: (l1, h1) :: rest =>
    let num := (j + 1) * bD - bN
    let den := (j + 2) * bD + bN
    decide (l1 * den ≤ l0 * num) &&
    decide (h0 * num ≤ h1 * den) &&
    checkUs bN bD (j + 1) ((l1, h1) :: rest)

def sumUsPosLo : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (l, _) :: rest => (if j % 2 = 0 then l else 0) + sumUsPosLo (j + 1) rest

def sumUsPosHi : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (_, h) :: rest => (if j % 2 = 0 then h else 0) + sumUsPosHi (j + 1) rest

def sumUsNegLo : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (l, _) :: rest => (if j % 2 = 0 then 0 else l) + sumUsNegLo (j + 1) rest

def sumUsNegHi : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (_, h) :: rest => (if j % 2 = 0 then 0 else h) + sumUsNegHi (j + 1) rest

def lastPair : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | [p] => p
  | _ :: rest => lastPair rest

def checkS (w : SWit) : Bool :=
  match w.us with
  | [] => false
  | (u0Lo, u0Hi) :: _ =>
    let (d0Lo, d0Hi) := lastPair w.us
    let posLo := sumUsPosLo 0 w.us
    let posHi := sumUsPosHi 0 w.us
    let negLo := sumUsNegLo 0 w.us
    let negHi := sumUsNegHi 0 w.us
    decide (0 < w.bN) &&
    decide (w.bN < w.bD) &&
    decide (w.us.length = 161) &&
    decide (u0Lo * (w.bN + w.bD) ≤ CSS * w.bN) &&
    decide (CSS * w.bN ≤ u0Hi * (w.bN + w.bD)) &&
    checkUs w.bN w.bD 0 w.us &&
    decide (w.d1Lo * (162 * w.bD + w.bN) ≤ d0Lo * (w.bD + 2 * w.bN)) &&
    decide (d0Hi * (w.bD + 2 * w.bN) ≤ w.d1Hi * (162 * w.bD + w.bN)) &&
    decide (w.d2Lo * (163 * w.bD + w.bN) ≤ w.d1Lo * (2 * w.bD + 2 * w.bN)) &&
    decide (w.d1Hi * (2 * w.bD + 2 * w.bN) ≤ w.d2Hi * (163 * w.bD + w.bN)) &&
    decide (w.d2Hi * (3 * w.bD + 2 * w.bN) ≤ w.d3Hi * (164 * w.bD + w.bN)) &&
    decide (w.sLo + 2 * negHi ≤ CSS + 2 * posLo + d0Lo + w.d1Lo / 2 + w.d2Lo / 4) &&
    decide (CSS + 2 * posHi + d0Hi + (w.d1Hi + 1) / 2 + (w.d2Hi + 3) / 4 + (w.d3Hi + 3) / 4 ≤ w.sHi + 2 * negLo)

private lemma checkUs_sound {bN bD : ℕ} (hb0 : 0 < bN) (hb1 : bN < bD) :
    let b : ℝ := (bN : ℝ) / bD
    ∀ (us : List (ℕ × ℕ)) (j : ℕ),
      checkUs bN bD j us = true →
      (∀ l0 h0, us.head? = some (l0, h0) →
        (l0 : ℝ) / CSS ≤ uSeq b j ∧ uSeq b j ≤ (h0 : ℝ) / CSS) →
      ((sumUsPosLo j us : ℝ) - (sumUsNegHi j us : ℝ)) / CSS ≤
        (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ∧
      (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ≤
        ((sumUsPosHi j us : ℝ) - (sumUsNegLo j us : ℝ)) / CSS ∧
      ((lastPair us).1 : ℝ) / CSS ≤ uSeq b (j + (us.length - 1)) ∧
      uSeq b (j + (us.length - 1)) ≤ ((lastPair us).2 : ℝ) / CSS
  | [], _, hchk, _ => by simp [checkUs] at hchk
  | [(l0, h0)], j, _, hhd => by
    have h0 := hhd l0 h0 rfl
    simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, sumUsPosLo, sumUsPosHi,
      sumUsNegLo, sumUsNegHi, lastPair, Nat.cast_zero, sub_self, zero_div, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, h0.1, h0.2⟩
  | (l0, h0) :: (l1, h1) :: rest, j, hchk, hhd => by
    let b : ℝ := (bN : ℝ) / bD
    have hCSS : (0 : ℝ) < CSS := by norm_num
    have hbD : 0 < bD := by omega
    have hbD_R : (0 : ℝ) < bD := by exact_mod_cast hbD
    simp only [checkUs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hl1_le, hh1_ge⟩, hchk_rest⟩ := hchk
    obtain ⟨hl0, hh0⟩ := hhd l0 h0 rfl
    have hnum_le : bN ≤ (j + 1) * bD := by nlinarith
    have hden_pos : (0 : ℝ) < (((j + 2) * bD + bN : ℕ) : ℝ) := by positivity
    have hratio : ((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b) =
        (((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ) := by
      dsimp only [b]; rw [Nat.cast_sub hnum_le]; push_cast
      field_simp [hbD_R.ne', show ((j : ℝ) + 2) * bD + bN ≠ 0 by positivity]
    have hl1 : (l1 : ℝ) / CSS ≤ uSeq b (j + 1) := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (l1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) ≤ (l0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) := by
        exact_mod_cast hl1_le
      calc (l1 : ℝ) / CSS ≤ ((l0 : ℝ) / CSS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCSS (mul_pos hCSS hden_pos)]; nlinarith
        _ ≤ uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hl0 (by positivity)
    have hh1 : uSeq b (j + 1) ≤ (h1 : ℝ) / CSS := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (h0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) ≤ (h1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) := by
        exact_mod_cast hh1_ge
      calc uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ))
          ≤ ((h0 : ℝ) / CSS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hh0 (by positivity)
        _ ≤ (h1 : ℝ) / CSS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCSS hden_pos) hCSS]; nlinarith
    have ih := checkUs_sound hb0 hb1 ((l1, h1) :: rest) (j + 1) hchk_rest fun a c hac => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩; exact ⟨hl1, hh1⟩
    have hlen : ((l0, h0) :: (l1, h1) :: rest).length - 1 = (((l1, h1) :: rest).length - 1) + 1 := by simp
    have hsum_split :
        (∑ i ∈ range (((l1, h1) :: rest).length - 1 + 1), rSeq b (j + i + 1)) =
        rSeq b (j + 1) + (∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1)) := by
      rw [sum_range_succ', add_comm]; simp only [Nat.add_zero]
      congr 1; refine sum_congr rfl fun i _ => by congr 1; omega
    have hexp : j + ((((l1, h1) :: rest).length - 1) + 1) = j + 1 + (((l1, h1) :: rest).length - 1) := by omega
    rw [hlen, hsum_split, hexp]
    refine ⟨?_, ?_, ih.2.2.1, ih.2.2.2⟩
    · rw [rSeq_succ_eq_alt j]
      simp only [sumUsPosLo, sumUsNegHi]
      by_cases hj : j % 2 = 0
      · have hev : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hev, one_mul, Nat.cast_add]
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CSS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : (l0 : ℝ) / CSS ≤ uSeq b j := hl0
        linarith [show ((l0 : ℝ) + sumUsPosLo (j + 1) ((l1, h1) :: rest) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CSS =
          (l0 : ℝ) / CSS + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CSS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CSS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CSS := hh0
        linarith [show ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (h0 + sumUsNegHi (j + 1) ((l1, h1) :: rest))) / CSS =
          -((h0 : ℝ) / CSS) + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CSS by ring]
    · rw [rSeq_succ_eq_alt j]
      simp only [sumUsPosHi, sumUsNegLo]
      by_cases hj : j % 2 = 0
      · have hev : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hev, one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CSS := ih.2.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CSS := hh0
        linarith [show ((h0 : ℝ) + sumUsPosHi (j + 1) ((l1, h1) :: rest) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CSS =
          (h0 : ℝ) / CSS + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CSS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CSS := ih.2.1
        have h0' : (l0 : ℝ) / CSS ≤ uSeq b j := hl0
        linarith [show ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (l0 + sumUsNegLo (j + 1) ((l1, h1) :: rest))) / CSS =
          -((l0 : ℝ) / CSS) + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CSS by ring]

theorem checkS_sound (w : SWit) (hchk : checkS w = true) :
    let b : ℝ := (w.bN : ℝ) / w.bD
    (w.sLo : ℝ) / CSS ≤ 1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ∧
    1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ≤ (w.sHi : ℝ) / CSS := by
  intro b
  have hCSS : (0 : ℝ) < CSS := by norm_num
  cases hus : w.us with
  | nil => simp [checkS, hus] at hchk
  | cons hd tl =>
    rcases hd with ⟨u0Lo, u0Hi⟩
    simp only [checkS, hus, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hlen⟩, hu0L_le⟩, hu0H_ge⟩, hcu⟩, hd1L_le⟩, hd1H_ge⟩, hd2L_le⟩, hd2H_ge⟩, hd3H_ge⟩, hsLo_le⟩, hsHi_ge⟩ := hchk
    have hbD : 0 < w.bD := by omega
    have hbD_R : (0 : ℝ) < w.bD := by exact_mod_cast hbD
    have hb_pos : 0 < b := div_pos (by exact_mod_cast hb0) hbD_R
    have hb_lt1 : b < 1 := by dsimp only [b]; rw [div_lt_one hbD_R]; exact_mod_cast hb1
    have hu0_eq : uSeq b 0 = (w.bN : ℝ) / ((w.bN + w.bD : ℕ) : ℝ) := by
      dsimp only [uSeq, b]; push_cast; field_simp [hbD_R.ne', show (w.bN : ℝ) + w.bD ≠ 0 by positivity]
    have hu0L : (u0Lo : ℝ) / CSS ≤ uSeq b 0 := by
      rw [hu0_eq, div_le_div_iff₀ hCSS (by exact_mod_cast (show 0 < w.bN + w.bD by omega))]
      have hR : (u0Lo : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) ≤ (CSS : ℝ) * w.bN := by exact_mod_cast hu0L_le
      linarith
    have hu0H : uSeq b 0 ≤ (u0Hi : ℝ) / CSS := by
      rw [hu0_eq, div_le_div_iff₀ (by exact_mod_cast (show 0 < w.bN + w.bD by omega)) hCSS]
      have hR : (CSS : ℝ) * w.bN ≤ (u0Hi : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) := by exact_mod_cast hu0H_ge
      linarith
    have hus_s := checkUs_sound hb0 hb1 ((u0Lo, u0Hi) :: tl) 0 hcu fun a c hac => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩; exact ⟨hu0L, hu0H⟩
    have hlen40 : ((u0Lo, u0Hi) :: tl).length - 1 = 160 := by omega
    rw [hlen40] at hus_s
    simp only [Nat.zero_add] at hus_s
    set d0 := lastPair ((u0Lo, u0Hi) :: tl)
    have hstep_ratio : ∀ m : ℕ, (((m + 1 : ℝ) + 2 * b) / ((160 + m + 2 : ℝ) + b)) =
        (((m + 1) * w.bD + 2 * w.bN : ℕ) : ℝ) / (((162 + m) * w.bD + w.bN : ℕ) : ℝ) := fun m => by
      dsimp only [b]; push_cast
      field_simp [hbD_R.ne', show ((162 : ℝ) + m) * w.bD + w.bN ≠ 0 by positivity]; ring
    have hd0L : (d0.1 : ℝ) / CSS ≤ iterDelta 0 (uSeq b) 160 := hus_s.2.2.1
    have hd0H : iterDelta 0 (uSeq b) 160 ≤ (d0.2 : ℝ) / CSS := hus_s.2.2.2
    have hd1_eq : iterDelta 1 (uSeq b) 160 = iterDelta 0 (uSeq b) 160 * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((162 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 1 160, iterDelta_uSeq_eq hb_pos 0 160, prod_range_one, prod_range_zero, mul_one]
      congr 1
      have h0 := hstep_ratio 0
      simpa using h0
    have hd2_eq : iterDelta 2 (uSeq b) 160 = iterDelta 1 (uSeq b) 160 * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((163 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 2 160, iterDelta_uSeq_eq hb_pos 1 160, prod_range_succ, ← mul_assoc]
      congr 1
      have h1 := hstep_ratio 1
      have e1 : (((1 : ℕ) : ℝ) + 1 + 2 * b) / (160 + ((1 : ℕ) : ℝ) + 2 + b) = ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((163 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h1
      exact e1
    have hd3_eq : iterDelta 3 (uSeq b) 160 = iterDelta 2 (uSeq b) 160 * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((164 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 3 160, iterDelta_uSeq_eq hb_pos 2 160, prod_range_succ, ← mul_assoc]
      congr 1
      have h2 := hstep_ratio 2
      have e2 : (((2 : ℕ) : ℝ) + 1 + 2 * b) / (160 + ((2 : ℕ) : ℝ) + 2 + b) = ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((164 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h2
      exact e2
    have hd1_den : (0 : ℝ) < ((162 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd2_den : (0 : ℝ) < ((163 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd3_den : (0 : ℝ) < ((164 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd1L : (w.d1Lo : ℝ) / CSS ≤ iterDelta 1 (uSeq b) 160 := by
      rw [hd1_eq]
      have hR : (w.d1Lo : ℝ) * ((162 * w.bD + w.bN : ℕ) : ℝ) ≤ (d0.1 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd1L_le
      calc (w.d1Lo : ℝ) / CSS ≤ ((d0.1 : ℝ) / CSS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((162 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCSS (mul_pos hCSS hd1_den)]
            have := mul_le_mul_of_nonneg_right hR hCSS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd0L (by positivity)
    have hd1H : iterDelta 1 (uSeq b) 160 ≤ (w.d1Hi : ℝ) / CSS := by
      rw [hd1_eq]
      have hR : (d0.2 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d1Hi : ℝ) * ((162 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd1H_ge
      calc _ ≤ ((d0.2 : ℝ) / CSS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((162 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd0H (by positivity)
        _ ≤ (w.d1Hi : ℝ) / CSS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCSS hd1_den) hCSS]
            have := mul_le_mul_of_nonneg_right hR hCSS.le; linarith
    have hd2L : (w.d2Lo : ℝ) / CSS ≤ iterDelta 2 (uSeq b) 160 := by
      rw [hd2_eq]
      have hR : (w.d2Lo : ℝ) * ((163 * w.bD + w.bN : ℕ) : ℝ) ≤ (w.d1Lo : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd2L_le
      calc (w.d2Lo : ℝ) / CSS ≤ ((w.d1Lo : ℝ) / CSS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((163 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCSS (mul_pos hCSS hd2_den)]
            have := mul_le_mul_of_nonneg_right hR hCSS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd1L (by positivity)
    have hd2H : iterDelta 2 (uSeq b) 160 ≤ (w.d2Hi : ℝ) / CSS := by
      rw [hd2_eq]
      have hR : (w.d1Hi : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d2Hi : ℝ) * ((163 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd2H_ge
      calc _ ≤ ((w.d1Hi : ℝ) / CSS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((163 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd1H (by positivity)
        _ ≤ (w.d2Hi : ℝ) / CSS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCSS hd2_den) hCSS]
            have := mul_le_mul_of_nonneg_right hR hCSS.le; linarith
    have hd3H : iterDelta 3 (uSeq b) 160 ≤ (w.d3Hi : ℝ) / CSS := by
      rw [hd3_eq]
      have hR : (w.d2Hi : ℝ) * ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d3Hi : ℝ) * ((164 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd3H_ge
      calc _ ≤ ((w.d2Hi : ℝ) / CSS) * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((164 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd2H (by positivity)
        _ ≤ (w.d3Hi : ℝ) / CSS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCSS hd3_den) hCSS]
            have := mul_le_mul_of_nonneg_right hR hCSS.le; linarith
    have htel := S_telescoping_bounds hb_pos hb_lt1 (N := 160) ⟨80, rfl⟩
    have hfl2 : ((w.d1Lo / 2 : ℕ) : ℝ) / CSS ≤ (w.d1Lo : ℝ) / CSS / 2 := by
      have := nat_div_le_real w.d1Lo 2 (by norm_num); linarith [div_le_div_of_nonneg_right this hCSS.le]
    have hfl4 : ((w.d2Lo / 4 : ℕ) : ℝ) / CSS ≤ (w.d2Lo : ℝ) / CSS / 4 := by
      have := nat_div_le_real w.d2Lo 4 (by norm_num); linarith [div_le_div_of_nonneg_right this hCSS.le]
    have hcl2 : (w.d1Hi : ℝ) / CSS / 2 ≤ (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CSS := by
      have := real_le_nat_cdiv w.d1Hi 2 (by norm_num); simp only [show w.d1Hi + 2 - 1 = w.d1Hi + 1 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCSS.le]
    have hcl4 : (w.d2Hi : ℝ) / CSS / 4 ≤ (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CSS := by
      have := real_le_nat_cdiv w.d2Hi 4 (by norm_num); simp only [show w.d2Hi + 4 - 1 = w.d2Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCSS.le]
    have hcl4_3 : (w.d3Hi : ℝ) / CSS / 4 ≤ (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CSS := by
      have := real_le_nat_cdiv w.d3Hi 4 (by norm_num); simp only [show w.d3Hi + 4 - 1 = w.d3Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCSS.le]
    constructor
    · have hR : (w.sLo : ℝ) + 2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) ≤
          (CSS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
          ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ) := by exact_mod_cast hsLo_le
      have hdiv := div_le_div_of_nonneg_right hR hCSS.le
      have h_eq : ((CSS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
            ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ)) / CSS -
            (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CSS =
          1 + 2 * (((sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CSS) +
            (d0.1 : ℝ) / CSS + ((w.d1Lo / 2 : ℕ) : ℝ) / CSS + ((w.d2Lo / 4 : ℕ) : ℝ) / CSS := by
        field_simp [hCSS.ne']; ring
      linarith [htel.1, hus_s.1, hd0L, hd1L, hd2L, hfl2, hfl4, hdiv, h_eq, add_div (w.sLo : ℝ) (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CSS : ℝ)]
    · have hR : (CSS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
          (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) ≤
          (w.sHi : ℝ) + 2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) := by exact_mod_cast hsHi_ge
      have hdiv := div_le_div_of_nonneg_right hR hCSS.le
      have h_eq : ((CSS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
            (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ)) / CSS -
            (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CSS =
          1 + 2 * (((sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CSS) +
            (d0.2 : ℝ) / CSS + (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CSS +
            (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CSS + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CSS := by
        field_simp [hCSS.ne']; ring
      linarith [htel.2, hus_s.2.1, hd0H, hd1H, hd2H, hd3H, hcl2, hcl4, hcl4_3, hdiv, h_eq, add_div (w.sHi : ℝ) (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CSS : ℝ)]

/-! ## 4. Flat Witness Literals & `decide +kernel` Verification -/

private def wS_Sa : SWit := ⟨3229, 20000, 1311530325, 1311530327, 18672019, 18672020, 377953, 1208065784995927, 1208065785101201, [(139007275388522,139007275388523), (53928867555134,53928867555135), (31362482229195,31362482229197), (21392537200178,21392537200180), (15909545509448,15909545509451), (12493671363841,12493671363844), (10185775917077,10185775917080), (8534750307571,8534750307574), (7302344827883,7302344827886), (6351666334872,6351666334875), (5598841263362,5598841263365), (4989809683468,4989809683471), (4488267738601,4488267738605), (4068993625329,4068993625333), (3713956892895,3713956892900), (3409949914956,3409949914961), (3147092012943,3147092012948), (2917854368155,2917854368161), (2716406693598,2716406693605), (2538168798260,2538168798267), (2379496140988,2379496140996), (2237455099227,2237455099236), (2109659587686,2109659587696), (1994150432873,1994150432883), (1889305059985,1889305059995), (1793769007363,1793769007374), (1706403383663,1706403383674), (1626244122110,1626244122121), (1552470069408,1552470069420), (1484377764335,1484377764348), (1421361333955,1421361333969), (1362896342212,1362896342226), (1308526718111,1308526718126), (1257854103354,1257854103369), (1210529115524,1210529115539), (1166244138928,1166244138943), (1124727342048,1124727342064), (1085737686235,1085737686252), (1049060740281,1049060740298), (1014505153933,1014505153950), (981899673121,981899673139), (951090602807,951090602825), (921939641510,921939641528), (894322025880,894322025898), (868124935041,868124935060), (843246113501,843246113520), (819592678681,819592678701), (797080085006,797080085026), (775631221222,775631221242), (755175621502,755175621522), (735648774047,735648774068), (716991513499,716991513520), (699149485615,699149485637), (682072674441,682072674464), (665714983680,665714983703), (650033865191,650033865215), (634989988587,634989988612), (620546946745,620546946771), (606670992794,606670992820), (593330804743,593330804770), (580497274445,580497274473), (568143318024,568143318052), (556243705278,556243705307), (544774905902,544774905931), (533714950621,533714950650), (523043305604,523043305633), (512740758696,512740758726), (502789316206,502789316236), (493172109128,493172109159), (483873307818,483873307849), (474878044246,474878044277), (466172341066,466172341097), (457743046813,457743046844), (449577776627,449577776658), (441664857960,441664857992), (433993280796,433993280828), (426552651943,426552651976), (419333153030,419333153064), (412325501854,412325501888), (405520916777,405520916811), (398911083896,398911083931), (392488126744,392488126779), (386244578286,386244578321), (380173355028,380173355064), (374267733043,374267733079), (368521325757,368521325793), (362928063347,362928063383), (357482173618,357482173654), (352178164234,352178164270), (347010806195,347010806231), (341975118461,341975118498), (337066353633,337066353670), (332279984601,332279984638), (327611692092,327611692129), (323057353045,323057353082), (318613029749,318613029787), (314274959690,314274959729), (310039546050,310039546090), (305903348813,305903348853), (301863076431,301863076471), (297915578013,297915578053), (294057835996,294057836036), (290286959265,290286959306), (286600176694,286600176735), (282994831068,282994831109), (279468373375,279468373416), (276018357430,276018357471), (272642434815,272642434857), (269338350112,269338350155), (266103936409,266103936453), (262937111061,262937111106), (259835871693,259835871739), (256798292423,256798292469), (253822520294,253822520341), (250906771906,250906771954), (248049330228,248049330276), (245248541581,245248541630), (242502812786,242502812836), (239810608461,239810608511), (237170448460,237170448510), (234580905447,234580905497), (232040602595,232040602645), (229548211403,229548211453), (227102449623,227102449674), (224702079296,224702079347), (222345904880,222345904932), (220032771477,220032771529), (217761563142,217761563195), (215531201281,215531201335), (213340643122,213340643177), (211188880261,211188880317), (209074937279,209074937335), (206997870421,206997870477), (204956766342,204956766398), (202950740909,202950740965), (200978938059,200978938115), (199040528708,199040528765), (197134709715,197134709773), (195260702887,195260702945), (193417754031,193417754090), (191605132052,191605132111), (189822128085,189822128145), (188068054671,188068054732), (186342244965,186342245027), (184644051981,184644052043), (182972847868,182972847930), (181328023218,181328023280), (179708986404,179708986466), (178115162945,178115163007), (176545994899,176545994961), (175000940279,175000940341), (173479472496,173479472559), (171981079824,171981079888), (170505264887,170505264952), (169051544166,169051544231), (167619447526,167619447591), (166208517764,166208517830), (164818310174,164818310240), (163448392128,163448392194), (162098342675,162098342741), (160767752155,160767752221)]⟩
private def wS_Sb : SWit := ⟨3229, 40000, 1440467051, 1440467052, 19091756, 19091757, 367854, 1107728966341512, 1107728966445857, [(74695227740637,74695227740638), (33000735551922,33000735551924), (20559279626196,20559279626199), (14707727433425,14707727433428), (11345551754254,11345551754258), (9178492549146,9178492549150), (7672946129647,7672946129651), (6570106559895,6570106559900), (5729771645668,5729771645673), (5069616420933,5069616420938), (4538233682701,4538233682706), (4101924478512,4101924478517), (3737710707060,3737710707066), (3429405268191,3429405268197), (3165287810393,3165287810400), (2936671033016,2936671033023), (2736984159578,2736984159585), (2561168740000,2561168740007), (2405269557286,2405269557294), (2266151057963,2266151057971), (2141296663900,2141296663909), (2028664084567,2028664084576), (1926579253998,1926579254008), (1833657405733,1833657405743), (1748743536860,1748743536870), (1670866937153,1670866937163), (1599206063813,1599206063824), (1533061123366,1533061123378), (1471832462741,1471832462754), (1415003386518,1415003386532), (1362126380487,1362126380501), (1312811981120,1312811981135), (1266719718164,1266719718179), (1223550694715,1223550694731), (1183041470507,1183041470524), (1144958989738,1144958989756), (1109096351706,1109096351724), (1075269265754,1075269265772), (1043313065127,1043313065146), (1013080179881,1013080179900), (984437988806,984437988826), (957266985880,957266985900), (931459208950,931459208971), (906916888054,906916888076), (883551278480,883551278503), (861281649857,861281649881), (840034407546,840034407570), (819742326620,819742326645), (800343882011,800343882037), (781782661066,781782661093), (764006846965,764006846993), (746968763251,746968763279), (730624471230,730624471258), (714933413240,714933413268), (699858095825,699858095853), (685363807718,685363807746), (671418368264,671418368292), (657991902533,657991902561), (645056639886,645056639915), (632586733199,632586733229), (620558096320,620558096351), (608948257662,608948257694), (597736228094,597736228126), (586902381533,586902381566), (576428346847,576428346880), (566296909828,566296909862), (556491924179,556491924213), (546998230547,546998230582), (537801582786,537801582821), (528888580696,528888580732), (520246608599,520246608635), (511863779159,511863779195), (503728881943,503728881979), (495831336259,495831336296), (488161147865,488161147902), (480708869180,480708869218), (473465562683,473465562722), (466422767194,466422767233), (459572466783,459572466822), (452907062073,452907062113), (446419343725,446419343765), (440102467908,440102467948), (433949933594,433949933634), (427955561514,427955561554), (422113474638,422113474678), (416418080052,416418080092), (410864052118,410864052159), (405446316815,405446316856), (400160037155,400160037196), (395000599604,395000599645), (389963601420,389963601461), (385044838835,385044838877), (380240296024,380240296067), (375546134793,375546134837), (370958684936,370958684980), (366474435211,366474435255), (362090024888,362090024933), (357802235830,357802235875), (353607985063,353607985108), (349504317805,349504317851), (345488400923,345488400970), (341557516779,341557516827), (337709057449,337709057497), (333940519280,333940519328), (330249497771,330249497819), (326633682747,326633682795), (323090853812,323090853861), (319618876064,319618876113), (316215696046,316215696096), (312879337930,312879337981), (309607899910,309607899961), (306399550790,306399550842), (303252526765,303252526818), (300165128370,300165128423), (297135717594,297135717648), (294162715149,294162715203), (291244597879,291244597934), (288379896309,288379896365), (285567192317,285567192373), (282805116925,282805116981), (280092348207,280092348264), (277427609298,277427609356), (274809666506,274809666564), (272237327513,272237327571), (269709439670,269709439729), (267224888373,267224888433), (264782595518,264782595579), (262381518029,262381518090), (260020646457,260020646518), (257699003647,257699003709), (255415643467,255415643529), (253169649593,253169649656), (250960134356,250960134420), (248786237637,248786237702), (246647125815,246647125880), (244541990761,244541990827), (242470048880,242470048946), (240430540192,240430540258), (238422727456,238422727523), (236445895334,236445895401), (234499349587,234499349655), (232582416311,232582416379), (230694441201,230694441270), (228834788851,228834788921), (227002842081,227002842151), (225198001292,225198001362), (223419683850,223419683920), (221667323495,221667323565), (219940369773,219940369843), (218238287493,218238287564), (216560556207,216560556278), (214906669706,214906669778), (213276135544,213276135617), (211668474575,211668474648), (210083220509,210083220582), (208519919489,208519919563), (206978129683,206978129757), (205457420888,205457420963), (203957374157,203957374232), (202477581432,202477581507), (201017645198,201017645273)]⟩
private def wLn_ln2 : LnWit := ⟨2, 1, 333333333333, 333333333334, 111111111110, 111111111112, 693147180552, 693147180571, [(333333333333,333333333334), (37037037036,37037037038), (4115226337,4115226338), (457247370,457247371), (50805263,50805264), (5645029,5645030), (627225,627226), (69691,69692), (7743,7744), (860,861), (95,96), (10,11), (1,2), (0,1)]⟩
private def wLn_Sa_lo : LnWit := ⟨1208065784995927, 1000000000000000, 94229885001, 94229885002, 8879271227, 8879271228, 189020555804, 189020555820, [(94229885001,94229885002), (836692706,836692707), (7429221,7429222), (65966,65967), (585,586), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sa_hi : LnWit := ⟨1208065785101201, 1000000000000000, 94229885044, 94229885045, 8879271235, 8879271236, 189020555891, 189020555907, [(94229885044,94229885045), (836692707,836692708), (7429221,7429222), (65966,65967), (585,586), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_lo : LnWit := ⟨1107728966341512, 1000000000000000, 51111394330, 51111394331, 2612374630, 2612374631, 102311943182, 102311943197, [(51111394330,51111394331), (133522109,133522110), (348809,348810), (911,912), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_hi : LnWit := ⟨1107728966445857, 1000000000000000, 51111394377, 51111394378, 2612374635, 2612374636, 102311943277, 102311943292, [(51111394377,51111394378), (133522110,133522111), (348809,348810), (911,912), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1vLo : LnWit := ⟨10137, 10000, 6803396732, 6803396733, 46286207, 46286208, 13607003404, 13607003419, [(6803396732,6803396733), (314903,314904), (14,15), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1vHi : LnWit := ⟨10165, 10000, 8182494421, 8182494422, 66953214, 66953215, 16365354085, 16365354100, [(8182494421,8182494422), (547844,547845), (36,37), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_lem31 : LnWit := ⟨3650000, 3179550, 68884479943, 68884479944, 4745071577, 4745071578, 137987490245, 137987490261, [(68884479943,68884479944), (326861787,326861788), (1550982,1550983), (7359,7360), (34,35), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_dp : LnWit := ⟨11712, 10000, 78850405305, 78850405306, 6217386416, 6217386417, 158028864220, 158028864237, [(78850405305,78850405306), (490243438,490243439), (3048032,3048033), (18950,18951), (117,118), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1dp : LnWit := ⟨19268, 10000, 316659833264, 316659833265, 100273450002, 100273450004, 655860595765, 655860595784, [(316659833264,316659833265), (31752573958,31752573960), (3183940137,3183940138), (319264662,319264663), (32013769,32013770), (3210131,3210132), (321890,321892), (32277,32278), (3236,3237), (324,325), (32,33), (3,4), (0,1), (0,1)]⟩
private def wLn_vLo : LnWit := ⟨17536, 10000, 273678094131, 273678094132, 74899699207, 74899699208, 561670817765, 561670817781, [(273678094131,273678094132), (20498406929,20498406931), (1535324513,1535324514), (114995344,114995345), (8613116,8613117), (645119,645120), (48319,48320), (3619,3620), (271,272), (20,21), (1,2), (0,1), (0,1), (0,1)]⟩

private theorem chk_Sa : checkS wS_Sa = true := by decide +kernel
private theorem chk_Sb : checkS wS_Sb = true := by decide +kernel
private theorem chk_ln2 : checkLn wLn_ln2 = true := by decide +kernel
private theorem chk_Sa_lo : checkLn wLn_Sa_lo = true := by decide +kernel
private theorem chk_Sa_hi : checkLn wLn_Sa_hi = true := by decide +kernel
private theorem chk_Sb_lo : checkLn wLn_Sb_lo = true := by decide +kernel
private theorem chk_Sb_hi : checkLn wLn_Sb_hi = true := by decide +kernel
private theorem chk_1vLo : checkLn wLn_1vLo = true := by decide +kernel
private theorem chk_1vHi : checkLn wLn_1vHi = true := by decide +kernel
private theorem chk_lem31 : checkLn wLn_lem31 = true := by decide +kernel
private theorem chk_dp : checkLn wLn_dp = true := by decide +kernel
private theorem chk_1dp : checkLn wLn_1dp = true := by decide +kernel
private theorem chk_vLo : checkLn wLn_vLo = true := by decide +kernel

theorem log2_bounds :
    (693147180552 : ℝ) / CS ≤ Real.log 2 ∧ Real.log 2 ≤ (693147180571 : ℝ) / CS := by
  simpa [wLn_ln2] using checkLn_sound wLn_ln2 chk_ln2

/-- Certified `logb 2 (p / q)` bracket when `p / q ≥ 1`, shifted down by `2^s` (`w.p = p`, `w.q = q * 2^s`). -/
private theorem logb2_of_wit_ge {w : LnWit} (hchk : checkLn w = true) (p q s : ℕ)
    (hp : w.p = p) (hq : w.q = q * 2 ^ s) (hq0 : 0 < q) (hge : w.q ≤ w.p) :
    (s : ℝ) + (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ (s : ℝ) + (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hqs : (0 : ℝ) < w.q := by rw [hq]; positivity
  have hshift : Real.logb 2 ((p : ℝ) / q) = (s : ℝ) + Real.log ((w.p : ℝ) / w.q) / Real.log 2 := by
    rw [Real.logb, hp, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (p : ℝ) / q = (2 : ℝ) ^ s * ((p : ℝ) / (q * (2 : ℝ) ^ s)) := by field_simp [hqR.ne', h2s.ne']
    have hp_pos : (0 : ℝ) < p := by
      have hwq_pos : 0 < w.q := by rw [hq]; exact Nat.mul_pos hq0 (Nat.two_pow_pos s)
      have : 0 < p := by omega
      exact_mod_cast this
    rw [hdiv, Real.log_mul h2s.ne' (by positivity), Real.log_pow, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  rw [hshift]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div hqs]; exact_mod_cast hge)
  constructor
  · have h1 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) ≤ Real.log ((w.p : ℝ) / w.q) / Real.log 2 :=
      div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 : Real.log ((w.p : ℝ) / w.q) / Real.log 2 ≤ ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) :=
      div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith

/-- Certified `logb 2 (p / q)` bracket when `p / q < 1`, shifted up by `2^s` (`w.p = p * 2^s`, `w.q = q`). -/
private theorem logb2_of_wit_lt {w : LnWit} (hchk : checkLn w = true) (p q s : ℕ)
    (hp : w.p = p * 2 ^ s) (hq : w.q = q) (hp0 : 0 < p) (hq0 : 0 < q) (hge : w.q ≤ w.p) :
    -(s : ℝ) + (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ -(s : ℝ) + (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hshift : Real.logb 2 ((p : ℝ) / q) = -(s : ℝ) + Real.log ((w.p : ℝ) / w.q) / Real.log 2 := by
    rw [Real.logb, hp, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (p : ℝ) / q = ((p * (2 : ℝ) ^ s) / q) / (2 : ℝ) ^ s := by field_simp [hqR.ne', h2s.ne']
    rw [hdiv, Real.log_div (by positivity) h2s.ne', Real.log_pow, sub_div,
      mul_div_cancel_right₀ _ hlog2_pos.ne']; ring
  rw [hshift]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div (by rw [hq]; exact hqR)]; exact_mod_cast hge)
  constructor
  · have h1 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) ≤ Real.log ((w.p : ℝ) / w.q) / Real.log 2 :=
      div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 : Real.log ((w.p : ℝ) / w.q) / Real.log 2 ≤ ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) :=
      div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith

lemma rpow_le_of_le_logb2 {x c : ℝ} (hx : 0 < x) (h : c ≤ Real.logb 2 x) : (2 : ℝ) ^ c ≤ x := by
  calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ Real.logb 2 x := rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx

lemma le_rpow_of_logb2_le {x c : ℝ} (hx : 0 < x) (h : Real.logb 2 x ≤ c) : x ≤ (2 : ℝ) ^ c := by
  calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ c := rpow_le_rpow_of_exponent_le (by norm_num) h

/-! ## 5. Locked Exact `LM08-R4A` (`964719 / 2000000 = 0.48236`) Constants & Certificates -/

def outR3 : ℚ := 48235089 / 100000000
noncomputable def TR3 : ℝ := 482350889 / 1000000000
noncomputable def ηR3 : ℝ := 523223092 / 1000000000
noncomputable def αR3 : ℝ := 3229 / 10000
noncomputable def γR3 : ℝ := 16771 / 3229
noncomputable def vLoR3 : ℝ := 137 / 10000
noncomputable def vHiR3 : ℝ := 165 / 10000
noncomputable def dR3 : ℝ := 365 / 10000
noncomputable def dpR3 : ℝ := 366 / 10000
noncomputable def βR3 : ℝ := 43 / 1000
noncomputable def ℓR3 : ℝ := 2 / 100

noncomputable def μR3 : ℝ := 1 / 3
noncomputable def δR3 : ℝ := 18 / 1000

/-- Binary entropy `h(x) = -(x log_2 x + (1 - x) log_2 (1 - x))`. -/
noncomputable def binEnt (x : ℝ) : ℝ := -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

theorem CA_alpha_bounds :
    (5020098136 / 100000000000 : ℝ) ≤ CA αR3 ∧ CA αR3 ≤ (5020098152 / 100000000000 : ℝ) := by
  have hS := checkS_sound wS_Sa chk_Sa
  dsimp only [wS_Sa] at hS
  push_cast at hS
  have hb_eq : ((3229 : ℝ) / 20000) = αR3 / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sa_lo 1208065784995927 CSS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sa_hi 1208065785101201 CSS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1208065784995927 : ℝ) / CSS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sa_lo, wLn_Sa_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 3229 / 10000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

theorem CA_half_alpha_bounds :
    (1384506678 / 100000000000 : ℝ) ≤ CA (αR3 / 2) ∧ CA (αR3 / 2) ≤ (1384506695 / 100000000000 : ℝ) := by
  have hS := checkS_sound wS_Sb chk_Sb
  dsimp only [wS_Sb] at hS
  push_cast at hS
  have hb_eq : ((3229 : ℝ) / 40000) = (αR3 / 2) / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sb_lo 1107728966341512 CSS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sb_hi 1107728966445857 CSS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1107728966341512 : ℝ) / CSS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sb_lo, wLn_Sb_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 3229 / 10000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

/-- **Master Moment Exponent Certificate**:
`(1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(5 / 10000000000) < 0`. -/
theorem cert_moment_neg :
    (1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(5 / 10000000000 : ℝ) := by
  have hca := CA_alpha_bounds.2
  unfold γR3 ηR3 TR3 at *
  linarith

/-- **Variance Certificate (`vLoR3 < v_* < vHiR3`)**:
`v_* = IA αR3 / (IA (αR3 / 2))^2 - 1 = 2 * ∑' j, (rSeq (αR3 / 4) (j + 1))^2 ∈ (0.0137, 0.0165)`. -/
theorem cert_vStar_bounds :
    vLoR3 < IA αR3 / (IA (αR3 / 2)) ^ 2 - 1 ∧ IA αR3 / (IA (αR3 / 2)) ^ 2 - 1 < vHiR3 := by
  have hI1 := IA_pos (a := αR3) (by unfold αR3; norm_num)
  have hI2 := IA_pos (a := αR3 / 2) (by unfold αR3; norm_num)
  have hq_pos : 0 < IA αR3 / (IA (αR3 / 2)) ^ 2 := div_pos hI1 (pow_pos hI2 2)
  have hlog_eq : Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) = CA αR3 - 2 * CA (αR3 / 2) := by
    unfold CA
    rw [Real.logb_div hI1.ne' (pow_ne_zero 2 hI2.ne'), Real.logb_pow]; ring
  have hlg_lo := logb2_of_wit_ge chk_1vLo 10137 10000 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_1vHi 10165 10000 0 rfl rfl (by norm_num) (by decide)
  dsimp only [wLn_1vLo, wLn_1vHi] at hlg_lo hlg_hi
  have hca := CA_alpha_bounds
  have hcb := CA_half_alpha_bounds
  have h1 : Real.logb 2 (1 + vLoR3) < Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) := by
    rw [hlog_eq, show (1 : ℝ) + vLoR3 = (10137 : ℝ) / 10000 by unfold vLoR3; norm_num]
    linarith [hlg_lo.2, hca.1, hcb.2]
  have h2 : Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) < Real.logb 2 (1 + vHiR3) := by
    rw [hlog_eq, show (1 : ℝ) + vHiR3 = (10165 : ℝ) / 10000 by unfold vHiR3; norm_num]
    linarith [hlg_hi.1, hca.2, hcb.1]
  have h1' : 1 + vLoR3 < IA αR3 / (IA (αR3 / 2)) ^ 2 := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by unfold vLoR3; norm_num : 0 < 1 + vLoR3),
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  have h2' : IA αR3 / (IA (αR3 / 2)) ^ 2 < 1 + vHiR3 := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq_pos,
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by unfold vHiR3; norm_num : 0 < 1 + vHiR3)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.1 Margin Certificate**: `βR3 + 7 / 10000 ≤ dR3 * logb 2 (dR3 / ((1 - dR3) * vHiR3))`. -/
theorem cert_lem31 :
    βR3 + (7 / 10000 : ℝ) ≤ dR3 * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) := by
  have hlg := logb2_of_wit_ge chk_lem31 3650000 1589775 1 rfl (by decide) (by norm_num) (by decide)
  dsimp only [wLn_lem31] at hlg
  have heq : dR3 / ((1 - dR3) * vHiR3) = (3650000 : ℝ) / 1589775 := by unfold dR3 vHiR3; norm_num
  rw [heq]; unfold βR3 dR3
  linarith [hlg.1]

/-- **Harmonic Sketch Sparsity Certificate (`eq:sparse`)**:
`binEnt dpR3 - dpR3 * logb 2 vLoR3 ≤ TR3 - 2 / 100`. -/
theorem cert_sketch_sparse :
    binEnt dpR3 - dpR3 * Real.logb 2 vLoR3 ≤ TR3 - (2 / 100 : ℝ) := by
  have hdp := logb2_of_wit_lt chk_dp 366 10000 5 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  have h1dp := logb2_of_wit_lt chk_1dp 9634 10000 1 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  have hvlo := logb2_of_wit_lt chk_vLo 137 10000 7 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_dp, wLn_1dp, wLn_vLo] at hdp h1dp hvlo
  push_cast at hdp h1dp hvlo
  unfold binEnt
  have e1 : dpR3 = (366 : ℝ) / 10000 := rfl
  have e2 : 1 - dpR3 = (9634 : ℝ) / 10000 := by unfold dpR3; norm_num
  have e3 : vLoR3 = (137 : ℝ) / 10000 := rfl
  rw [e2]
  have h1 := hdp.1; have h2 := h1dp.1; have h3 := hvlo.1
  rw [← e1] at h1; rw [← e3] at h3
  unfold dpR3 TR3 at *
  linarith

theorem cert_TR3_lt_out : TR3 + (1 : ℝ) / (2 : ℝ) ^ 32 < (outR3 : ℝ) := by
  unfold TR3 outR3; norm_num

/-! ## 6. Exact `r0R3` Entropy & Log Certificates for Zero-Regime `dp`-Balanced Pillar B -/

private theorem checkLn_bounds {w : LnWit} (hchk : checkLn w = true) : 0 < w.q ∧ w.q ≤ w.p := by
  cases hpws : w.pws with
  | nil => simp [checkLn, hpws] at hchk
  | cons hd tl =>
    rcases hd with ⟨l0, h0⟩
    simp only [checkLn, hpws, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1.1.1.1.1.1.1.1.1.1.1, hchk.1.1.1.1.1.1.1.1.1.1.1.2⟩

private theorem logb2_of_wit_lt_cross {w : LnWit} (hchk : checkLn w = true) (p q s : ℕ)
    (hp0 : 0 < p) (hq0 : 0 < q) (hcross : w.p * q = w.q * (2 ^ s * p)) :
    -(s : ℝ) + (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ -(s : ℝ) + (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  obtain ⟨hwq0, hqp⟩ := checkLn_bounds hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hwqR : (0 : ℝ) < w.q := by exact_mod_cast hwq0
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hrat : (w.p : ℝ) / w.q = (2 : ℝ) ^ s * ((p : ℝ) / q) := by
    have hcR : (w.p : ℝ) * q = (w.q : ℝ) * ((2 : ℝ) ^ s * p) := by exact_mod_cast hcross
    field_simp [hwqR.ne', hqR.ne']; linarith
  have hshift : Real.logb 2 ((p : ℝ) / q) = -(s : ℝ) + Real.log ((w.p : ℝ) / w.q) / Real.log 2 := by
    rw [Real.logb, hrat, Real.log_mul h2s.ne' (by positivity), Real.log_pow, add_div,
      mul_div_cancel_right₀ _ hlog2_pos.ne']; ring
  rw [hshift]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div hwqR]; exact_mod_cast hqp)
  constructor
  · have h1 := div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 := div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith

private theorem logb2_of_wit_ge_cross {w : LnWit} (hchk : checkLn w = true) (p q : ℕ)
    (hq0 : 0 < q) (hcross : w.p * q = w.q * p) :
    (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  obtain ⟨hwq0, hqp⟩ := checkLn_bounds hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hwqR : (0 : ℝ) < w.q := by exact_mod_cast hwq0
  have hrat : (p : ℝ) / q = (w.p : ℝ) / w.q := by
    have hcR : (w.p : ℝ) * q = (w.q : ℝ) * p := by exact_mod_cast hcross
    field_simp [hwqR.ne', hqR.ne']; linarith
  rw [hrat, Real.logb]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div hwqR]; exact_mod_cast hqp)
  constructor
  · have h1 := div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 := div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith


/-! ## 7. Exact `r0R3 = 1672194 / 10^8` Binary-Entropy Witness -/

noncomputable def r0R3 : ℝ := 16721939 / 1000000000

private def wLn_r0 : LnWit :=
  ⟨16721939, 15625000, 33911678629, 33911678630, 1150001947, 1150001948, 67849374208, 67849374223, [(33911678629,33911678630), (38998496,38998497), (44848,44849), (51,52), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩

private def wLn_1r0 : LnWit :=
  ⟨983278061, 500000000, 325817575077, 325817575078, 106157092229, 106157092230, 676283851504, 676283851521, [(325817575077,325817575078), (34587846367,34587846368), (3671745196,3671745197), (389781793,389781794), (41378101,41378102), (4392578,4392579), (466303,466304), (49501,49502), (5254,5255), (557,558), (59,60), (6,7), (0,1), (0,1)]⟩

private theorem chk_r0 : checkLn wLn_r0 = true := by decide +kernel
private theorem chk_1r0 : checkLn wLn_1r0 = true := by decide +kernel

theorem cert_log2_r0 :
    (-590211404431 / 100000000000 : ℝ) ≤ Real.logb 2 r0R3 ∧
    Real.logb 2 r0R3 ≤ (-590211404427 / 100000000000 : ℝ) := by
  have h := logb2_of_wit_lt_cross chk_r0 16721939 1000000000 6 (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_r0] at h
  push_cast at h
  have hr : ((16721939 : ℝ) / 1000000000) = r0R3 := rfl
  rw [hr] at h
  constructor <;> linarith [h.1, h.2]

theorem cert_log2_1r0 :
    (-2432864122 / 100000000000 : ℝ) ≤ Real.logb 2 (1 - r0R3) ∧
    Real.logb 2 (1 - r0R3) ≤ (-2432864116 / 100000000000 : ℝ) := by
  have h := logb2_of_wit_lt_cross chk_1r0 983278061 1000000000 1 (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_1r0] at h
  push_cast at h
  have hr : ((983278061 : ℝ) / 1000000000) = 1 - r0R3 := by unfold r0R3; norm_num
  rw [hr] at h
  constructor <;> linarith [h.1, h.2]

theorem cert_r0_binEnt :
    (12261661012 / 100000000000 : ℝ) ≤ binEnt r0R3 ∧
    binEnt r0R3 ≤ (12261661019 / 100000000000 : ℝ) := by
  have h1 := cert_log2_r0
  have h2 := cert_log2_1r0
  unfold binEnt r0R3 at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SS.Fast.Harmonic

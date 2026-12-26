import Submission.Fast.Harmonic.FourierCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Zero-Gamma Witnessed Integer-Interval Certificate for `LM08-R4A` (`964719 / 2000000 = 0.48236`)

Uses flat literal `ℕ` witness lists (`LnWit`, `SWit`, `RegCert`) verified in $O(1)$-depth kernel reduction
via `decide +kernel` at fixed scale `CS = 10^12`:

1. `LnWit` / `checkLn`: 13-term `artanh` series (`Real.hasSum_log_sub_log_of_abs_lt_one`) enclosing
   `Real.log (p / q)` on `[1, 2]` to `< 2e-11`, giving `logb 2` and `2^x` brackets for all Pillar A
   and 14-regime Pillar B constants (zero legacy `Score.Pow` dependency!).
2. `SWit` / `checkS`: 40-term Fourier recurrence `uSeq` + 3-step alternating midpoint telescoping
   (`FourierCore.S_telescoping_bounds`) enclosing `S(a/2)` and `CA a = a - log_2 S(a/2)` to `< 4e-8`
   (zero Gamma/Beta/Legendre/Euler-`E_j`!).
3. Certified Pillar A inequalities (`cert_moment_neg`, `cert_vStar_bounds`, `cert_lem31`,
   `cert_sketch_sparse`, `cert_TR3_lt_out`) and 14 contiguous `d_M`-adaptive Pillar B regime
   certificates (`r4Reg00`..`r4Reg13`, `r4Regimes_ok`, `r4Regimes_chain`, `checkRegCert_sound`).
-/

open Finset Real

namespace SS.Fast.Harmonic

/-! ## 1. Fixed Scale `CS = 10^12` & Elementary Division Lemmas -/

/-- Fixed scale `CS = 10^12`. -/
abbrev CS : ℕ := 1000000000000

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
    decide (w.us.length = 41) &&
    decide (u0Lo * (w.bN + w.bD) ≤ CS * w.bN) &&
    decide (CS * w.bN ≤ u0Hi * (w.bN + w.bD)) &&
    checkUs w.bN w.bD 0 w.us &&
    decide (w.d1Lo * (42 * w.bD + w.bN) ≤ d0Lo * (w.bD + 2 * w.bN)) &&
    decide (d0Hi * (w.bD + 2 * w.bN) ≤ w.d1Hi * (42 * w.bD + w.bN)) &&
    decide (w.d2Lo * (43 * w.bD + w.bN) ≤ w.d1Lo * (2 * w.bD + 2 * w.bN)) &&
    decide (w.d1Hi * (2 * w.bD + 2 * w.bN) ≤ w.d2Hi * (43 * w.bD + w.bN)) &&
    decide (w.d2Hi * (3 * w.bD + 2 * w.bN) ≤ w.d3Hi * (44 * w.bD + w.bN)) &&
    decide (w.sLo + 2 * negHi ≤ CS + 2 * posLo + d0Lo + w.d1Lo / 2 + w.d2Lo / 4) &&
    decide (CS + 2 * posHi + d0Hi + (w.d1Hi + 1) / 2 + (w.d2Hi + 3) / 4 + (w.d3Hi + 3) / 4 ≤ w.sHi + 2 * negLo)

private lemma checkUs_sound {bN bD : ℕ} (hb0 : 0 < bN) (hb1 : bN < bD) :
    let b : ℝ := (bN : ℝ) / bD
    ∀ (us : List (ℕ × ℕ)) (j : ℕ),
      checkUs bN bD j us = true →
      (∀ l0 h0, us.head? = some (l0, h0) →
        (l0 : ℝ) / CS ≤ uSeq b j ∧ uSeq b j ≤ (h0 : ℝ) / CS) →
      ((sumUsPosLo j us : ℝ) - (sumUsNegHi j us : ℝ)) / CS ≤
        (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ∧
      (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ≤
        ((sumUsPosHi j us : ℝ) - (sumUsNegLo j us : ℝ)) / CS ∧
      ((lastPair us).1 : ℝ) / CS ≤ uSeq b (j + (us.length - 1)) ∧
      uSeq b (j + (us.length - 1)) ≤ ((lastPair us).2 : ℝ) / CS
  | [], _, hchk, _ => by simp [checkUs] at hchk
  | [(l0, h0)], j, _, hhd => by
    have h0 := hhd l0 h0 rfl
    simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, sumUsPosLo, sumUsPosHi,
      sumUsNegLo, sumUsNegHi, lastPair, Nat.cast_zero, sub_self, zero_div, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, h0.1, h0.2⟩
  | (l0, h0) :: (l1, h1) :: rest, j, hchk, hhd => by
    let b : ℝ := (bN : ℝ) / bD
    have hCS : (0 : ℝ) < CS := by norm_num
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
    have hl1 : (l1 : ℝ) / CS ≤ uSeq b (j + 1) := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (l1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) ≤ (l0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) := by
        exact_mod_cast hl1_le
      calc (l1 : ℝ) / CS ≤ ((l0 : ℝ) / CS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hden_pos)]; nlinarith
        _ ≤ uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hl0 (by positivity)
    have hh1 : uSeq b (j + 1) ≤ (h1 : ℝ) / CS := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (h0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) ≤ (h1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) := by
        exact_mod_cast hh1_ge
      calc uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ))
          ≤ ((h0 : ℝ) / CS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hh0 (by positivity)
        _ ≤ (h1 : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hden_pos) hCS]; nlinarith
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
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : (l0 : ℝ) / CS ≤ uSeq b j := hl0
        linarith [show ((l0 : ℝ) + sumUsPosLo (j + 1) ((l1, h1) :: rest) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS =
          (l0 : ℝ) / CS + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CS := hh0
        linarith [show ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (h0 + sumUsNegHi (j + 1) ((l1, h1) :: rest))) / CS =
          -((h0 : ℝ) / CS) + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS by ring]
    · rw [rSeq_succ_eq_alt j]
      simp only [sumUsPosHi, sumUsNegLo]
      by_cases hj : j % 2 = 0
      · have hev : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hev, one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CS := ih.2.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CS := hh0
        linarith [show ((h0 : ℝ) + sumUsPosHi (j + 1) ((l1, h1) :: rest) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS =
          (h0 : ℝ) / CS + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CS := ih.2.1
        have h0' : (l0 : ℝ) / CS ≤ uSeq b j := hl0
        linarith [show ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (l0 + sumUsNegLo (j + 1) ((l1, h1) :: rest))) / CS =
          -((l0 : ℝ) / CS) + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS by ring]

theorem checkS_sound (w : SWit) (hchk : checkS w = true) :
    let b : ℝ := (w.bN : ℝ) / w.bD
    (w.sLo : ℝ) / CS ≤ 1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ∧
    1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ≤ (w.sHi : ℝ) / CS := by
  intro b
  have hCS : (0 : ℝ) < CS := by norm_num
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
    have hu0L : (u0Lo : ℝ) / CS ≤ uSeq b 0 := by
      rw [hu0_eq, div_le_div_iff₀ hCS (by exact_mod_cast (show 0 < w.bN + w.bD by omega))]
      have hR : (u0Lo : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) ≤ (CS : ℝ) * w.bN := by exact_mod_cast hu0L_le
      linarith
    have hu0H : uSeq b 0 ≤ (u0Hi : ℝ) / CS := by
      rw [hu0_eq, div_le_div_iff₀ (by exact_mod_cast (show 0 < w.bN + w.bD by omega)) hCS]
      have hR : (CS : ℝ) * w.bN ≤ (u0Hi : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) := by exact_mod_cast hu0H_ge
      linarith
    have hus_s := checkUs_sound hb0 hb1 ((u0Lo, u0Hi) :: tl) 0 hcu fun a c hac => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩; exact ⟨hu0L, hu0H⟩
    have hlen40 : ((u0Lo, u0Hi) :: tl).length - 1 = 40 := by omega
    rw [hlen40] at hus_s
    simp only [Nat.zero_add] at hus_s
    set d0 := lastPair ((u0Lo, u0Hi) :: tl)
    have hstep_ratio : ∀ m : ℕ, (((m + 1 : ℝ) + 2 * b) / ((40 + m + 2 : ℝ) + b)) =
        (((m + 1) * w.bD + 2 * w.bN : ℕ) : ℝ) / (((42 + m) * w.bD + w.bN : ℕ) : ℝ) := fun m => by
      dsimp only [b]; push_cast
      field_simp [hbD_R.ne', show ((42 : ℝ) + m) * w.bD + w.bN ≠ 0 by positivity]; ring
    have hd0L : (d0.1 : ℝ) / CS ≤ iterDelta 0 (uSeq b) 40 := hus_s.2.2.1
    have hd0H : iterDelta 0 (uSeq b) 40 ≤ (d0.2 : ℝ) / CS := hus_s.2.2.2
    have hd1_eq : iterDelta 1 (uSeq b) 40 = iterDelta 0 (uSeq b) 40 * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 1 40, iterDelta_uSeq_eq hb_pos 0 40, prod_range_one, prod_range_zero, mul_one]
      congr 1
      have h0 := hstep_ratio 0
      simpa using h0
    have hd2_eq : iterDelta 2 (uSeq b) 40 = iterDelta 1 (uSeq b) 40 * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 2 40, iterDelta_uSeq_eq hb_pos 1 40, prod_range_succ, ← mul_assoc]
      congr 1
      have h1 := hstep_ratio 1
      have e1 : (((1 : ℕ) : ℝ) + 1 + 2 * b) / (40 + ((1 : ℕ) : ℝ) + 2 + b) = ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h1
      exact e1
    have hd3_eq : iterDelta 3 (uSeq b) 40 = iterDelta 2 (uSeq b) 40 * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 3 40, iterDelta_uSeq_eq hb_pos 2 40, prod_range_succ, ← mul_assoc]
      congr 1
      have h2 := hstep_ratio 2
      have e2 : (((2 : ℕ) : ℝ) + 1 + 2 * b) / (40 + ((2 : ℕ) : ℝ) + 2 + b) = ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h2
      exact e2
    have hd1_den : (0 : ℝ) < ((42 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd2_den : (0 : ℝ) < ((43 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd3_den : (0 : ℝ) < ((44 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd1L : (w.d1Lo : ℝ) / CS ≤ iterDelta 1 (uSeq b) 40 := by
      rw [hd1_eq]
      have hR : (w.d1Lo : ℝ) * ((42 * w.bD + w.bN : ℕ) : ℝ) ≤ (d0.1 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd1L_le
      calc (w.d1Lo : ℝ) / CS ≤ ((d0.1 : ℝ) / CS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hd1_den)]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd0L (by positivity)
    have hd1H : iterDelta 1 (uSeq b) 40 ≤ (w.d1Hi : ℝ) / CS := by
      rw [hd1_eq]
      have hR : (d0.2 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d1Hi : ℝ) * ((42 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd1H_ge
      calc _ ≤ ((d0.2 : ℝ) / CS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd0H (by positivity)
        _ ≤ (w.d1Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd1_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have hd2L : (w.d2Lo : ℝ) / CS ≤ iterDelta 2 (uSeq b) 40 := by
      rw [hd2_eq]
      have hR : (w.d2Lo : ℝ) * ((43 * w.bD + w.bN : ℕ) : ℝ) ≤ (w.d1Lo : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd2L_le
      calc (w.d2Lo : ℝ) / CS ≤ ((w.d1Lo : ℝ) / CS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hd2_den)]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd1L (by positivity)
    have hd2H : iterDelta 2 (uSeq b) 40 ≤ (w.d2Hi : ℝ) / CS := by
      rw [hd2_eq]
      have hR : (w.d1Hi : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d2Hi : ℝ) * ((43 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd2H_ge
      calc _ ≤ ((w.d1Hi : ℝ) / CS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd1H (by positivity)
        _ ≤ (w.d2Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd2_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have hd3H : iterDelta 3 (uSeq b) 40 ≤ (w.d3Hi : ℝ) / CS := by
      rw [hd3_eq]
      have hR : (w.d2Hi : ℝ) * ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d3Hi : ℝ) * ((44 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd3H_ge
      calc _ ≤ ((w.d2Hi : ℝ) / CS) * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd2H (by positivity)
        _ ≤ (w.d3Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd3_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have htel := S_telescoping_bounds hb_pos hb_lt1 (N := 40) ⟨20, rfl⟩
    have hfl2 : ((w.d1Lo / 2 : ℕ) : ℝ) / CS ≤ (w.d1Lo : ℝ) / CS / 2 := by
      have := nat_div_le_real w.d1Lo 2 (by norm_num); linarith [div_le_div_of_nonneg_right this hCS.le]
    have hfl4 : ((w.d2Lo / 4 : ℕ) : ℝ) / CS ≤ (w.d2Lo : ℝ) / CS / 4 := by
      have := nat_div_le_real w.d2Lo 4 (by norm_num); linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl2 : (w.d1Hi : ℝ) / CS / 2 ≤ (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d1Hi 2 (by norm_num); simp only [show w.d1Hi + 2 - 1 = w.d1Hi + 1 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl4 : (w.d2Hi : ℝ) / CS / 4 ≤ (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d2Hi 4 (by norm_num); simp only [show w.d2Hi + 4 - 1 = w.d2Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl4_3 : (w.d3Hi : ℝ) / CS / 4 ≤ (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d3Hi 4 (by norm_num); simp only [show w.d3Hi + 4 - 1 = w.d3Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    constructor
    · have hR : (w.sLo : ℝ) + 2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) ≤
          (CS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
          ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ) := by exact_mod_cast hsLo_le
      have hdiv := div_le_div_of_nonneg_right hR hCS.le
      have h_eq : ((CS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
            ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ)) / CS -
            (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS =
          1 + 2 * (((sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS) +
            (d0.1 : ℝ) / CS + ((w.d1Lo / 2 : ℕ) : ℝ) / CS + ((w.d2Lo / 4 : ℕ) : ℝ) / CS := by
        field_simp [hCS.ne']; ring
      linarith [htel.1, hus_s.1, hd0L, hd1L, hd2L, hfl2, hfl4, hdiv, h_eq, add_div (w.sLo : ℝ) (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CS : ℝ)]
    · have hR : (CS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
          (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) ≤
          (w.sHi : ℝ) + 2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) := by exact_mod_cast hsHi_ge
      have hdiv := div_le_div_of_nonneg_right hR hCS.le
      have h_eq : ((CS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
            (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ)) / CS -
            (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS =
          1 + 2 * (((sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS) +
            (d0.2 : ℝ) / CS + (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CS +
            (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CS + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CS := by
        field_simp [hCS.ne']; ring
      linarith [htel.2, hus_s.2.1, hd0H, hd1H, hd2H, hd3H, hcl2, hcl4, hcl4_3, hdiv, h_eq, add_div (w.sHi : ℝ) (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CS : ℝ)]

/-! ## 4. Flat Witness Literals & `decide +kernel` Verification -/

private def wS_Sa : SWit := ⟨323, 2000, 30807584, 30807585, 1658098, 1658099, 124767, 1208125886012, 1208125917870, [(139044339216,139044339217), (53938782527,53938782528), (31366899154,31366899155), (21394916075,21394916077), (15910953279,15910953282), (12494546367,12494546370), (10186330931,10186330934), (8535100664,8535100667), (7302558156,7302558160), (6351784703,6351784707), (5598892066,5598892071), (4989811426,4989811431), (4488233299,4488233304), (4068932190,4068932195), (3713875151,3713875157), (3409852824,3409852831), (3146983302,3146983310), (2917736879,2917736887), (2716282614,2716282622), (2538039829,2538039838), (2379363615,2379363624), (2237320068,2237320077), (2109522885,2109522894), (1994012723,1994012732), (1889166873,1889166883), (1793630769,1793630779), (1706265435,1706265445), (1626106737,1626106747), (1552333467,1552333477), (1484242119,1484242130), (1421226785,1421226796), (1362762999,1362763011), (1308394666,1308394679), (1257723409,1257723422), (1210399828,1210399842), (1166116295,1166116309), (1124600967,1124600981), (1085612796,1085612810), (1048937343,1048937358), (1014383252,1014383268), (981779264,981779280)]⟩
private def wS_Sb : SWit := ⟨323, 4000, 27174729, 27174731, 1363443, 1363444, 97788, 1107761101397, 1107761126690, [(74716631968,74716631969), (33008897722,33008897724), (20563929871,20563929874), (14710838026,14710838029), (11347823044,11347823047), (9180245612,9180245616), (7674352129,7674352133), (6571266400,6571266405), (5730749270,5730749275), (5070454621,5070454626), (4538962344,4538962350), (4102565202,4102565209), (3738279554,3738279561), (3429914466,3429914474), (3165746858,3165746866), (2937087437,2937087445), (2737363943,2737363952), (2561516800,2561516810), (2405589922,2405589933), (2266447076,2266447087), (2141571145,2141571156), (2028919406,2028919417), (1926817442,1926817454), (1833880201,1833880213), (1748952443,1748952455), (1671063261,1671063274), (1599390948,1599390961), (1533235571,1533235585), (1471997359,1471997374), (1415159516,1415159531), (1362274441,1362274456), (1312952596,1312952611), (1266853446,1266853461), (1223678038,1223678053), (1183162882,1183162898), (1145074879,1145074896), (1109207091,1109207108), (1075375193,1075375210), (1043414488,1043414506), (1013177380,1013177399), (984531225,984531244)]⟩
private def wLn_ln2 : LnWit := ⟨2, 1, 333333333333, 333333333334, 111111111110, 111111111112, 693147180552, 693147180571, [(333333333333,333333333334), (37037037036,37037037038), (4115226337,4115226338), (457247370,457247371), (50805263,50805264), (5645029,5645030), (627225,627226), (69691,69692), (7743,7744), (860,861), (95,96), (10,11), (1,2), (0,1)]⟩
private def wLn_Sa_lo : LnWit := ⟨1208125886012, 1000000000000, 94254538353, 94254538354, 8883918000, 8883918001, 189070304354, 189070304370, [(94254538353,94254538354), (837349589,837349590), (7438945,7438946), (66086,66087), (587,588), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sa_hi : LnWit := ⟨1208125917870, 1000000000000, 94254551421, 94254551422, 8883920463, 8883920464, 189070330726, 189070330742, [(94254551421,94254551422), (837349938,837349939), (7438950,7438951), (66087,66088), (587,588), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_lo : LnWit := ⟨1107761101397, 1000000000000, 51125861145, 51125861146, 2613853677, 2613853678, 102340952617, 102340952634, [(51125861145,51125861146), (133635520,133635521), (349303,349304), (913,914), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_hi : LnWit := ⟨1107761126690, 1000000000000, 51125872531, 51125872532, 2613854842, 2613854843, 102340975449, 102340975465, [(51125872531,51125872532), (133635609,133635610), (349304,349305), (913,914), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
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

def outR3 : ℚ := 964719 / 2000000
noncomputable def TR3 : ℝ := 4823592 / 10000000
noncomputable def ηR3 : ℝ := 52323328 / 100000000
noncomputable def αR3 : ℝ := 323 / 1000
noncomputable def γR3 : ℝ := 1677 / 323
noncomputable def vLoR3 : ℝ := 137 / 10000
noncomputable def vHiR3 : ℝ := 165 / 10000
noncomputable def dR3 : ℝ := 365 / 10000
noncomputable def dpR3 : ℝ := 366 / 10000
noncomputable def βR3 : ℝ := 43 / 1000
noncomputable def ℓR3 : ℝ := 2 / 100

noncomputable def μR3 : ℝ := 32907 / 100000
noncomputable def δR3 : ℝ := 18 / 1000

/-- Binary entropy `h(x) = -(x log_2 x + (1 - x) log_2 (1 - x))`. -/
noncomputable def binEnt (x : ℝ) : ℝ := -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

theorem CA_alpha_bounds :
    (50229171 / 1000000000 : ℝ) ≤ CA αR3 ∧ CA αR3 ≤ (50229210 / 1000000000 : ℝ) := by
  have hS := checkS_sound wS_Sa chk_Sa
  dsimp only [wS_Sa] at hS
  push_cast at hS
  have hb_eq : ((323 : ℝ) / 2000) = αR3 / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sa_lo 1208125886012 CS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sa_hi 1208125917870 CS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1208125886012 : ℝ) / CS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sa_lo, wLn_Sa_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 323 / 1000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

theorem CA_half_alpha_bounds :
    (13853182 / 1000000000 : ℝ) ≤ CA (αR3 / 2) ∧ CA (αR3 / 2) ≤ (13853216 / 1000000000 : ℝ) := by
  have hS := checkS_sound wS_Sb chk_Sb
  dsimp only [wS_Sb] at hS
  push_cast at hS
  have hb_eq : ((323 : ℝ) / 4000) = (αR3 / 2) / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sb_lo 1107761101397 CS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sb_hi 1107761126690 CS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1107761101397 : ℝ) / CS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sb_lo, wLn_Sb_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 323 / 1000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

/-- **Master Moment Exponent Certificate**:
`(1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(3 / 10000000) < 0`. -/
theorem cert_moment_neg :
    (1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(3 / 10000000 : ℝ) := by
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

theorem cert_TR3_lt_out : TR3 + (1 : ℝ) / (2 : ℝ) ^ 22 < (outR3 : ℝ) := by
  unfold TR3 outR3; norm_num

/-! ## 6. Generic Multi-Regime Pillar B Certificate (`LM08-R4A`: 14 Discrete `d_M` Regimes) -/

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

/-- Exact witnessed certificate for one discrete `d_M` regime of `LM08-R4A` (`964719 / 2000000 = 0.48236`). -/
structure RegCert where
  dLoNum : ℕ
  dHiNum : ℕ
  ρNum : ℕ
  B0Num : ℕ
  rNum : ℕ
  gamNum : ℕ
  kRho : ℕ
  k1Rho : ℕ
  k12Rho : ℕ
  lpLo9 : ℕ
  lpHi9 : ℕ
  lqLo9 : ℕ
  lqHi9 : ℕ
  l2qHi9 : ℕ
  Hlo9 : ℕ
  Hhi9 : ℕ
  H2hi9 : ℕ
  lgRlo9 : ℕ
  lgRmixHi9 : ℕ
  wRho : LnWit
  w1Rho : LnWit
  w12Rho : LnWit
  wR : LnWit
  wRmix : LnWit

namespace RegCert

noncomputable def dLo (rc : RegCert) : ℝ := (rc.dLoNum : ℝ) / 1000000
noncomputable def dHi (rc : RegCert) : ℝ := (rc.dHiNum : ℝ) / 1000000
noncomputable def ρ (rc : RegCert) : ℝ := (rc.ρNum : ℝ) / 1000000
noncomputable def B0 (rc : RegCert) : ℝ := (rc.B0Num : ℝ) / 1000000
noncomputable def r (rc : RegCert) : ℝ := (rc.rNum : ℝ) / 10000
noncomputable def gam (rc : RegCert) : ℝ := (rc.gamNum : ℝ) / 1000000
noncomputable def lpLo (rc : RegCert) : ℝ := (rc.lpLo9 : ℝ) / 1000000000
noncomputable def lpHi (rc : RegCert) : ℝ := (rc.lpHi9 : ℝ) / 1000000000
noncomputable def lqLo (rc : RegCert) : ℝ := (rc.lqLo9 : ℝ) / 1000000000
noncomputable def lqHi (rc : RegCert) : ℝ := (rc.lqHi9 : ℝ) / 1000000000
noncomputable def l2qHi (rc : RegCert) : ℝ := (rc.l2qHi9 : ℝ) / 1000000000
noncomputable def Hlo (rc : RegCert) : ℝ := (rc.Hlo9 : ℝ) / 1000000000
noncomputable def Hhi (rc : RegCert) : ℝ := (rc.Hhi9 : ℝ) / 1000000000
noncomputable def H2hi (rc : RegCert) : ℝ := (rc.H2hi9 : ℝ) / 1000000000
noncomputable def lgRlo (rc : RegCert) : ℝ := (rc.lgRlo9 : ℝ) / 1000000000
noncomputable def lgRmixHi (rc : RegCert) : ℝ := (rc.lgRmixHi9 : ℝ) / 1000000000

end RegCert

/-- Kernel-decidable witness verifier for one `RegCert`. -/
def checkRegCert (rc : RegCert) : Bool :=
  let diff9 := 1000000000 - rc.Hlo9 - rc.ρNum * 1000
  let absDiff9 := if diff9 ≤ rc.B0Num * 1000 then rc.B0Num * 1000 - diff9 else diff9 - rc.B0Num * 1000
  checkLn rc.wRho &&
  checkLn rc.w1Rho &&
  checkLn rc.w12Rho &&
  checkLn rc.wR &&
  checkLn rc.wRmix &&
  decide (rc.dLoNum < rc.dHiNum) &&
  decide (rc.dHiNum ≤ 18000) &&
  decide (15000 ≤ rc.ρNum) &&
  decide (rc.ρNum ≤ 45000) &&
  decide (10000 < rc.rNum) &&
  decide (1000000 ≤ rc.gamNum) &&
  decide (rc.gamNum ≤ 7000000) &&
  decide (0 < rc.lgRlo9) &&
  decide (rc.wRho.p * 1000000 = rc.wRho.q * (2 ^ rc.kRho * rc.ρNum)) &&
  decide (rc.w1Rho.p * 1000000 = rc.w1Rho.q * (2 ^ rc.k1Rho * (1000000 - rc.ρNum))) &&
  decide (rc.w12Rho.p * 1000000 = rc.w12Rho.q * (2 ^ rc.k12Rho * (1000000 - 2 * rc.ρNum))) &&
  decide (rc.wR.p * 10000 = rc.wR.q * rc.rNum) &&
  decide (rc.wRmix.p * (2 * rc.rNum * 10000) = rc.wRmix.q * (rc.rNum * rc.rNum + 100000000)) &&
  decide (rc.lpLo9 * 693147180552 + 1000000000 * rc.wRho.sHi ≤ 1000000000 * rc.kRho * 693147180552) &&
  decide (1000000000 * rc.kRho * 693147180571 ≤ rc.lpHi9 * 693147180571 + 1000000000 * rc.wRho.sLo) &&
  decide (rc.lqLo9 * 693147180552 + 1000000000 * rc.w1Rho.sHi ≤ 1000000000 * rc.k1Rho * 693147180552) &&
  decide (1000000000 * rc.k1Rho * 693147180571 ≤ rc.lqHi9 * 693147180571 + 1000000000 * rc.w1Rho.sLo) &&
  decide (1000000000 * rc.k12Rho * 693147180571 ≤ rc.l2qHi9 * 693147180571 + 1000000000 * rc.w12Rho.sLo) &&
  decide (rc.lgRlo9 * 693147180571 ≤ 1000000000 * rc.wR.sLo) &&
  decide (1000000000 * rc.wRmix.sHi ≤ rc.lgRmixHi9 * 693147180552) &&
  decide (1000000000 ≤ rc.lpHi9) &&
  decide (rc.lpHi9 ≤ 6000000000) &&
  decide (rc.lpLo9 ≤ rc.lpHi9) &&
  decide (rc.lqHi9 ≤ 1000000000) &&
  decide (rc.lqLo9 ≤ rc.lqHi9) &&
  decide (rc.l2qHi9 ≤ 1000000000) &&
  decide (rc.Hlo9 * 1000000 ≤ rc.ρNum * rc.lpLo9 + (1000000 - rc.ρNum) * rc.lqLo9) &&
  decide (rc.ρNum * rc.lpHi9 + (1000000 - rc.ρNum) * rc.lqHi9 ≤ rc.Hhi9 * 1000000) &&
  decide (2 * rc.ρNum * (rc.lpHi9 - 1000000000) + (1000000 - 2 * rc.ρNum) * rc.l2qHi9 ≤ rc.H2hi9 * 1000000) &&
  decide (rc.Hhi9 + rc.ρNum * 1000 < 500000000) &&
  decide (rc.ρNum * 1000 < rc.Hlo9) &&
  decide (rc.Hlo9 + rc.ρNum * 1000 < 1000000000) &&
  decide (32907 * (rc.H2hi9 + 2 * rc.ρNum * 1000) ≤ 19000000000000) &&
  decide (100 * (rc.dHiNum * 100000000 + 32907 * (1000000 + rc.lgRmixHi9)) ≤ 29 * 32907 * rc.lgRlo9) &&
  decide (diff9 * 1000000000000 ≤ 2 * (1000000 - 2 * rc.ρNum) * rc.lgRlo9 * rc.gamNum) &&
  decide (10000000000000000 + 32 * 32907 * absDiff9 ≤ 9647180000000000 + 100 * 32907 * (rc.Hlo9 - rc.ρNum * 1000)) &&
  decide (32907 * ((3000000000 - rc.Hlo9 + rc.ρNum * 1000) * 1000000 + 2 * rc.gamNum * rc.lgRmixHi9) +
    2 * (rc.gamNum - 1000000) * rc.dHiNum * 100000000 ≤ 96471800000000000000) &&
  decide (100000000000 + 32907 * rc.ρNum ≤ 48235900000 + 52323328000 + rc.dLoNum * 100000)

/-- Complete analytic and rate specification implied by `checkRegCert rc = true`. -/
structure RegSpec (rc : RegCert) : Prop where
  hd_lt : rc.dLoNum < rc.dHiNum
  hd_le : rc.dHiNum ≤ 18000
  hρ_lo : 15000 ≤ rc.ρNum
  hρ_hi : rc.ρNum ≤ 45000
  hr_gt : 10000 < rc.rNum
  hgam_lo : (1 : ℝ) ≤ rc.gam
  hgam_hi : rc.gam ≤ 7
  hlgRlo_pos : 0 < rc.lgRlo
  hρ_ge : (2 : ℝ) ^ (-rc.lpHi) ≤ rc.ρ
  hρ_le : rc.ρ ≤ (2 : ℝ) ^ (-rc.lpLo)
  h1ρ_ge : (2 : ℝ) ^ (-rc.lqHi) ≤ 1 - rc.ρ
  h1ρ_le : 1 - rc.ρ ≤ (2 : ℝ) ^ (-rc.lqLo)
  h2ρ_ge : (2 : ℝ) ^ (-(rc.lpHi - 1)) ≤ 2 * rc.ρ
  h12ρ_ge : (2 : ℝ) ^ (-rc.l2qHi) ≤ 1 - 2 * rc.ρ
  hr_ge : (2 : ℝ) ^ rc.lgRlo ≤ rc.r
  hrmix_le : (rc.r + rc.r⁻¹) / 2 ≤ (2 : ℝ) ^ rc.lgRmixHi
  hlpHi_lo : (1 : ℝ) ≤ rc.lpHi
  hlpHi_hi : rc.lpHi ≤ 6
  hlpLo_le : rc.lpLo ≤ rc.lpHi
  hlqHi_hi : rc.lqHi ≤ 1
  hlqLo_le : rc.lqLo ≤ rc.lqHi
  hl2qHi_hi : rc.l2qHi ≤ 1
  hHlo_le : rc.Hlo ≤ rc.ρ * rc.lpLo + (1 - rc.ρ) * rc.lqLo
  hHhi_ge : rc.ρ * rc.lpHi + (1 - rc.ρ) * rc.lqHi ≤ rc.Hhi
  hH2hi_ge : 2 * rc.ρ * (rc.lpHi - 1) + (1 - 2 * rc.ρ) * rc.l2qHi ≤ rc.H2hi
  hHhi_half : rc.Hhi + rc.ρ < 1 / 2
  hHlo_gt_ρ : rc.ρ < rc.Hlo
  hHlo_lt1 : rc.Hlo + rc.ρ < 1
  hBadP : μR3 * (rc.H2hi + 2 * rc.ρ) ≤ 19 / 100
  hDev : rc.dHi / μR3 + 1 / 1000 + rc.lgRmixHi ≤ (29 / 100) * rc.lgRlo
  hGam_slope : 1 - rc.Hlo - rc.ρ ≤ 2 * (1 - 2 * rc.ρ) * rc.lgRlo * rc.gam
  hInt : (1 - μR3 * (rc.Hlo - rc.ρ)) / 2 + |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100) * μR3 ≤ 4823590 / 10000000
  hClip : ((3 - rc.Hlo + rc.ρ) / 2 + rc.gam * rc.lgRmixHi) * μR3 + (rc.gam - 1) * rc.dHi ≤ 4823590 / 10000000
  hPair : 1 - rc.dLo + μR3 * rc.ρ - ηR3 ≤ 4823590 / 10000000

set_option maxHeartbeats 600000 in
/-- Generic soundness theorem: any `RegCert` passing `checkRegCert` satisfies `RegSpec`. -/
theorem checkRegCert_sound (rc : RegCert) (hchk : checkRegCert rc = true) : RegSpec rc := by
  dsimp only [checkRegCert] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  rcases hchk with
    ⟨hcRho, hc1Rho, hc12Rho, hcR, hcRmix,
     hd_lt, hd_le, hρ_lo, hρ_hi, hr_gt, hgam_loN, hgam_hiN, hlgRlo_posN,
     hcrRho, hcr1Rho, hcr12Rho, hcrR, hcrRmix,
     hbpLo, hbpHi, hbqLo, hbqHi, hb2qHi, hbrLo, hbrMix,
     hlp1, hlp6, hlpOrd, hlq1, hlqOrd, hl2q1,
     hHloN, hHhiN, hH2hiN, hHhiHalfN, hHloGtN, hHloLt1N,
     hBadPN, hDevN, hSlopeN, hIntN, hClipN, hPairN⟩
  have h1ρ_pos : 0 < 1000000 - rc.ρNum := by omega
  have h12ρ_pos : 0 < 1000000 - 2 * rc.ρNum := by omega
  have hρ_pos : 0 < rc.ρNum := by omega
  have hlogRho := logb2_of_wit_lt_cross hcRho rc.ρNum 1000000 rc.kRho hρ_pos (by norm_num) hcrRho
  have hlog1Rho := logb2_of_wit_lt_cross hc1Rho (1000000 - rc.ρNum) 1000000 rc.k1Rho h1ρ_pos (by norm_num) hcr1Rho
  have hlog12Rho := logb2_of_wit_lt_cross hc12Rho (1000000 - 2 * rc.ρNum) 1000000 rc.k12Rho h12ρ_pos (by norm_num) hcr12Rho
  have hlogR := logb2_of_wit_ge_cross hcR rc.rNum 10000 (by norm_num) hcrR
  have hlogRmix := logb2_of_wit_ge_cross hcRmix (rc.rNum * rc.rNum + 100000000) (2 * rc.rNum * 10000) (by positivity) hcrRmix
  have hρR_pos : (0 : ℝ) < rc.ρ := by unfold RegCert.ρ; positivity
  have h1ρ_eq : (1 : ℝ) - rc.ρ = ((1000000 - rc.ρNum : ℕ) : ℝ) / 1000000 := by
    unfold RegCert.ρ; rw [Nat.cast_sub (by omega : rc.ρNum ≤ 1000000)]; push_cast; ring
  have h12ρ_eq : (1 : ℝ) - 2 * rc.ρ = ((1000000 - 2 * rc.ρNum : ℕ) : ℝ) / 1000000 := by
    unfold RegCert.ρ; rw [Nat.cast_sub (by omega : 2 * rc.ρNum ≤ 1000000)]; push_cast; ring
  have h1ρR_pos : (0 : ℝ) < 1 - rc.ρ := by rw [h1ρ_eq]; positivity
  have h12ρR_pos : (0 : ℝ) < 1 - 2 * rc.ρ := by rw [h12ρ_eq]; positivity
  have hrR_pos : (0 : ℝ) < rc.r := by unfold RegCert.r; positivity
  have hrmix_eq : (rc.r + rc.r⁻¹) / 2 = ((rc.rNum * rc.rNum + 100000000 : ℕ) : ℝ) / ((2 * rc.rNum * 10000 : ℕ) : ℝ) := by
    unfold RegCert.r; push_cast
    have hrne : (rc.rNum : ℝ) ≠ 0 := by positivity
    field_simp [hrne]; ring
  have hρ_ge' : (2 : ℝ) ^ (-rc.lpHi) ≤ rc.ρ := by
    refine rpow_le_of_le_logb2 hρR_pos ?_
    have hR : (1000000000 : ℝ) * rc.kRho * 693147180571 ≤
        (rc.lpHi9 : ℝ) * 693147180571 + 1000000000 * rc.wRho.sLo := by exact_mod_cast hbpHi
    unfold RegCert.ρ RegCert.lpHi; linarith [hlogRho.1]
  have hρ_le' : rc.ρ ≤ (2 : ℝ) ^ (-rc.lpLo) := by
    refine le_rpow_of_logb2_le hρR_pos ?_
    have hR : (rc.lpLo9 : ℝ) * 693147180552 + 1000000000 * rc.wRho.sHi ≤
        1000000000 * rc.kRho * 693147180552 := by exact_mod_cast hbpLo
    unfold RegCert.ρ RegCert.lpLo; linarith [hlogRho.2]
  have h1ρ_ge' : (2 : ℝ) ^ (-rc.lqHi) ≤ 1 - rc.ρ := by
    refine rpow_le_of_le_logb2 h1ρR_pos ?_
    rw [h1ρ_eq]
    have hR : (1000000000 : ℝ) * rc.k1Rho * 693147180571 ≤
        (rc.lqHi9 : ℝ) * 693147180571 + 1000000000 * rc.w1Rho.sLo := by exact_mod_cast hbqHi
    unfold RegCert.lqHi; linarith [hlog1Rho.1]
  have h1ρ_le' : 1 - rc.ρ ≤ (2 : ℝ) ^ (-rc.lqLo) := by
    refine le_rpow_of_logb2_le h1ρR_pos ?_
    rw [h1ρ_eq]
    have hR : (rc.lqLo9 : ℝ) * 693147180552 + 1000000000 * rc.w1Rho.sHi ≤
        1000000000 * rc.k1Rho * 693147180552 := by exact_mod_cast hbqLo
    unfold RegCert.lqLo; linarith [hlog1Rho.2]
  have h2ρ_ge' : (2 : ℝ) ^ (-(rc.lpHi - 1)) ≤ 2 * rc.ρ := by
    rw [show -(rc.lpHi - 1) = (1 : ℝ) + -rc.lpHi by ring, rpow_add (by norm_num), rpow_one]
    exact mul_le_mul_of_nonneg_left hρ_ge' (by norm_num)
  have h12ρ_ge' : (2 : ℝ) ^ (-rc.l2qHi) ≤ 1 - 2 * rc.ρ := by
    refine rpow_le_of_le_logb2 h12ρR_pos ?_
    rw [h12ρ_eq]
    have hR : (1000000000 : ℝ) * rc.k12Rho * 693147180571 ≤
        (rc.l2qHi9 : ℝ) * 693147180571 + 1000000000 * rc.w12Rho.sLo := by exact_mod_cast hb2qHi
    unfold RegCert.l2qHi; linarith [hlog12Rho.1]
  have hr_ge' : (2 : ℝ) ^ rc.lgRlo ≤ rc.r := by
    refine rpow_le_of_le_logb2 hrR_pos ?_
    have hR : (rc.lgRlo9 : ℝ) * 693147180571 ≤ 1000000000 * rc.wR.sLo := by exact_mod_cast hbrLo
    unfold RegCert.r RegCert.lgRlo; linarith [hlogR.1]
  have hrmix_le' : (rc.r + rc.r⁻¹) / 2 ≤ (2 : ℝ) ^ rc.lgRmixHi := by
    refine le_rpow_of_logb2_le (by positivity) ?_
    rw [hrmix_eq]
    have hR : (1000000000 : ℝ) * rc.wRmix.sHi ≤ (rc.lgRmixHi9 : ℝ) * 693147180552 := by exact_mod_cast hbrMix
    unfold RegCert.lgRmixHi; linarith [hlogRmix.2]
  have hρ_le_1M : rc.ρNum ≤ 1000000 := by clear * - hρ_hi; omega
  have h2ρ_le_1M : 2 * rc.ρNum ≤ 1000000 := by clear * - hρ_hi; omega
  have hHlo_le_1B : rc.Hlo9 ≤ 1000000000 := by clear * - hHloLt1N; omega
  have hρ_le_1Bsub : rc.ρNum * 1000 ≤ 1000000000 - rc.Hlo9 := by clear * - hHloLt1N; omega
  have hρ_le_Hlo : rc.ρNum * 1000 ≤ rc.Hlo9 := by clear * - hHloGtN; omega
  have hHlo_le_3B : rc.Hlo9 ≤ 3000000000 := by clear * - hHloLt1N; omega
  refine {
    hd_lt := hd_lt, hd_le := hd_le, hρ_lo := hρ_lo, hρ_hi := hρ_hi, hr_gt := hr_gt,
    hgam_lo := by
      unfold RegCert.gam
      have h : (1000000 : ℝ) ≤ rc.gamNum := by exact_mod_cast hgam_loN
      linarith only [h],
    hgam_hi := by
      unfold RegCert.gam
      have h : (rc.gamNum : ℝ) ≤ 7000000 := by exact_mod_cast hgam_hiN
      linarith only [h],
    hlgRlo_pos := by unfold RegCert.lgRlo; positivity,
    hρ_ge := hρ_ge', hρ_le := hρ_le', h1ρ_ge := h1ρ_ge', h1ρ_le := h1ρ_le',
    h2ρ_ge := h2ρ_ge', h12ρ_ge := h12ρ_ge', hr_ge := hr_ge', hrmix_le := hrmix_le',
    hlpHi_lo := by
      unfold RegCert.lpHi
      have h : (1000000000 : ℝ) ≤ rc.lpHi9 := by exact_mod_cast hlp1
      linarith only [h],
    hlpHi_hi := by
      unfold RegCert.lpHi
      have h : (rc.lpHi9 : ℝ) ≤ 6000000000 := by exact_mod_cast hlp6
      linarith only [h],
    hlpLo_le := by
      unfold RegCert.lpLo RegCert.lpHi
      have h : (rc.lpLo9 : ℝ) ≤ rc.lpHi9 := by exact_mod_cast hlpOrd
      linarith only [h],
    hlqHi_hi := by
      unfold RegCert.lqHi
      have h : (rc.lqHi9 : ℝ) ≤ 1000000000 := by exact_mod_cast hlq1
      linarith only [h],
    hlqLo_le := by
      unfold RegCert.lqLo RegCert.lqHi
      have h : (rc.lqLo9 : ℝ) ≤ rc.lqHi9 := by exact_mod_cast hlqOrd
      linarith only [h],
    hl2qHi_hi := by
      unfold RegCert.l2qHi
      have h : (rc.l2qHi9 : ℝ) ≤ 1000000000 := by exact_mod_cast hl2q1
      linarith only [h],
    hHlo_le := by
      have hR : (rc.Hlo9 : ℝ) * 1000000 ≤ (rc.ρNum : ℝ) * rc.lpLo9 + ((1000000 - rc.ρNum : ℕ) : ℝ) * rc.lqLo9 := by
        exact_mod_cast hHloN
      rw [Nat.cast_sub hρ_le_1M] at hR; push_cast at hR
      unfold RegCert.Hlo RegCert.ρ RegCert.lpLo RegCert.lqLo; linarith only [hR],
    hHhi_ge := by
      have hR : (rc.ρNum : ℝ) * rc.lpHi9 + ((1000000 - rc.ρNum : ℕ) : ℝ) * rc.lqHi9 ≤ (rc.Hhi9 : ℝ) * 1000000 := by
        exact_mod_cast hHhiN
      rw [Nat.cast_sub hρ_le_1M] at hR; push_cast at hR
      unfold RegCert.Hhi RegCert.ρ RegCert.lpHi RegCert.lqHi; linarith only [hR],
    hH2hi_ge := by
      have hR : 2 * (rc.ρNum : ℝ) * ((rc.lpHi9 - 1000000000 : ℕ) : ℝ) +
          ((1000000 - 2 * rc.ρNum : ℕ) : ℝ) * rc.l2qHi9 ≤ (rc.H2hi9 : ℝ) * 1000000 := by exact_mod_cast hH2hiN
      rw [Nat.cast_sub hlp1, Nat.cast_sub h2ρ_le_1M] at hR; push_cast at hR
      unfold RegCert.H2hi RegCert.ρ RegCert.lpHi RegCert.l2qHi; linarith only [hR],
    hHhi_half := by
      have hR : (rc.Hhi9 : ℝ) + (rc.ρNum : ℝ) * 1000 < 500000000 := by exact_mod_cast hHhiHalfN
      unfold RegCert.Hhi RegCert.ρ; linarith only [hR],
    hHlo_gt_ρ := by
      have hR : (rc.ρNum : ℝ) * 1000 < (rc.Hlo9 : ℝ) := by exact_mod_cast hHloGtN
      unfold RegCert.Hlo RegCert.ρ; linarith only [hR],
    hHlo_lt1 := by
      have hR : (rc.Hlo9 : ℝ) + (rc.ρNum : ℝ) * 1000 < 1000000000 := by exact_mod_cast hHloLt1N
      unfold RegCert.Hlo RegCert.ρ; linarith only [hR],
    hBadP := by
      have hR : 32907 * ((rc.H2hi9 : ℝ) + 2 * (rc.ρNum : ℝ) * 1000) ≤ 19000000000000 := by exact_mod_cast hBadPN
      unfold μR3 RegCert.H2hi RegCert.ρ; linarith only [hR],
    hDev := by
      have hR : 100 * ((rc.dHiNum : ℝ) * 100000000 + 32907 * (1000000 + (rc.lgRmixHi9 : ℝ))) ≤
          29 * 32907 * (rc.lgRlo9 : ℝ) := by exact_mod_cast hDevN
      unfold μR3 RegCert.dHi RegCert.lgRmixHi RegCert.lgRlo; linarith only [hR],
    hGam_slope := by
      have hsub : ((1000000000 - rc.Hlo9 - rc.ρNum * 1000 : ℕ) : ℝ) =
          1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 := by
        rw [Nat.cast_sub hρ_le_1Bsub, Nat.cast_sub hHlo_le_1B]; push_cast; rfl
      have hR : ((1000000000 - rc.Hlo9 - rc.ρNum * 1000 : ℕ) : ℝ) * 1000000000000 ≤
          2 * ((1000000 - 2 * rc.ρNum : ℕ) : ℝ) * (rc.lgRlo9 : ℝ) * (rc.gamNum : ℝ) := by exact_mod_cast hSlopeN
      rw [hsub, Nat.cast_sub h2ρ_le_1M] at hR; push_cast at hR
      unfold RegCert.Hlo RegCert.ρ RegCert.lgRlo RegCert.gam; linarith only [hR],
    hInt := by
      set diff9 := 1000000000 - rc.Hlo9 - rc.ρNum * 1000
      have hdiffR : (diff9 : ℝ) = 1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 := by
        dsimp only [diff9]; rw [Nat.cast_sub hρ_le_1Bsub, Nat.cast_sub hHlo_le_1B]; push_cast; rfl
      have habs_eq : ((if diff9 ≤ rc.B0Num * 1000 then rc.B0Num * 1000 - diff9 else diff9 - rc.B0Num * 1000 : ℕ) : ℝ) =
          |(diff9 : ℝ) - (rc.B0Num : ℝ) * 1000| := by
        split_ifs with hle
        · have hleR : (diff9 : ℝ) ≤ (rc.B0Num : ℝ) * 1000 := by exact_mod_cast hle
          rw [Nat.cast_sub hle, abs_of_nonpos (by linarith only [hleR])]; push_cast; ring
        · have hgt : rc.B0Num * 1000 ≤ diff9 := le_of_not_ge hle
          have hgeR : (rc.B0Num : ℝ) * 1000 ≤ (diff9 : ℝ) := by exact_mod_cast hgt
          rw [Nat.cast_sub hgt, abs_of_nonneg (by linarith only [hgeR])]; push_cast; rfl
      have hR : (10000000000000000 : ℝ) +
          32 * 32907 * ((if diff9 ≤ rc.B0Num * 1000 then rc.B0Num * 1000 - diff9 else diff9 - rc.B0Num * 1000 : ℕ) : ℝ) ≤
          9647180000000000 + 100 * 32907 * ((rc.Hlo9 - rc.ρNum * 1000 : ℕ) : ℝ) := by exact_mod_cast hIntN
      rw [habs_eq, hdiffR, Nat.cast_sub hρ_le_Hlo] at hR; push_cast at hR
      have habs_sc : |1 - rc.Hlo - rc.ρ - rc.B0| = |1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 - (rc.B0Num : ℝ) * 1000| / 1000000000 := by
        unfold RegCert.Hlo RegCert.ρ RegCert.B0
        rw [show (1 : ℝ) - (rc.Hlo9 : ℝ) / 1000000000 - (rc.ρNum : ℝ) / 1000000 - (rc.B0Num : ℝ) / 1000000 =
          (1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 - (rc.B0Num : ℝ) * 1000) / 1000000000 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      rw [habs_sc]; unfold μR3 RegCert.Hlo RegCert.ρ; linarith only [hR],
    hClip := by
      have hR : 32907 * (((3000000000 - rc.Hlo9 + rc.ρNum * 1000 : ℕ) : ℝ) * 1000000 +
            2 * (rc.gamNum : ℝ) * (rc.lgRmixHi9 : ℝ)) +
          2 * ((rc.gamNum - 1000000 : ℕ) : ℝ) * (rc.dHiNum : ℝ) * 100000000 ≤
          96471800000000000000 := by exact_mod_cast hClipN
      rw [Nat.cast_add, Nat.cast_sub hHlo_le_3B, Nat.cast_sub hgam_loN] at hR; push_cast at hR
      unfold μR3 RegCert.Hlo RegCert.ρ RegCert.gam RegCert.lgRmixHi RegCert.dHi; linarith only [hR],
    hPair := by
      have hR : (100000000000 : ℝ) + 32907 * (rc.ρNum : ℝ) ≤
          48235900000 + 52323328000 + (rc.dLoNum : ℝ) * 100000 := by exact_mod_cast hPairN
      unfold μR3 ηR3 RegCert.dLo RegCert.ρ; linarith only [hR] }

def r4Reg00 : RegCert :=
  ⟨0, 532, 16994, 858794, 10470, 6708345, 6, 1, 1, 5878830719, 5878830720, 24727872, 24727873, 49886985, 124212495, 124212497, 214013125, 66261442, 1521124,
   ⟨16994, 15625, 41969404334, 41969404335, 1761430900, 1761430901, 83988144955, 83988144971, [(41969404334,41969404335), (73926205,73926206), (130215,130216), (229,230), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨491503, 250000, 325693894697, 325693894698, 106076513042, 106076513044, 676007125462, 676007125480, [(325693894697,325693894698), (34548472668,34548472670), (3664781511,3664781512), (388747243,388747244), (41236951,41236953), (4374271,4374273), (464007,464008), (49220,49221), (5221,5222), (553,554), (58,59), (6,7), (0,1), (0,1)]⟩,
   ⟨241503, 125000, 317877343432, 317877343433, 101046005467, 101046005469, 658568158067, 658568158083, [(317877343432,317877343433), (32120235782,32120235784), (3245621520,3245621521), (327957089,327957090), (33138753,33138754), (3348538,3348539), (338356,338357), (34189,34190), (3454,3455), (349,350), (35,36), (3,4), (0,1), (0,1)]⟩,
   ⟨1047, 1000, 22960429897, 22960429898, 527181341, 527181342, 45928931886, 45928931902, [(22960429897,22960429898), (12104310,12104311), (6381,6382), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨2096209, 2094000, 527181341, 527181342, 277920, 277921, 1054362779, 1054362794, [(527181341,527181342), (146,147), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg01 : RegCert :=
  ⟨532, 813, 18610, 847827, 10585, 5368137, 6, 1, 1, 5747778134, 5747778135, 27101523, 27101524, 54721923, 133563314, 133563316, 229397476, 82021269, 2330315,
   ⟨3722, 3125, 87191470717, 87191470718, 7602352565, 7602352566, 174826875028, 174826875044, [(87191470717,87191470718), (662860301,662860302), (5039297,5039298), (38310,38311), (291,292), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨98139, 50000, 324958316176, 324958316177, 105597907251, 105597907253, 674361835650, 674361835668, [(324958316176,324958316177), (34314918131,34314918133), (3623583542,3623583543), (382642838,382642839), (40406282,40406284), (4266818,4266820), (450567,450568), (47578,47580), (5024,5025), (530,531), (55,57), (5,7), (0,1), (0,1)]⟩,
   ⟨48139, 25000, 316370199209, 316370199210, 100090102947, 100090102949, 655216834515, 655216834534, [(316370199209,316370199210), (31665525808,31665525809), (3169405737,3169405739), (317226146,317226147), (31751197,31751198), (3177980,3177981), (318084,318085), (31837,31838), (3186,3187), (318,319), (31,32), (3,4), (0,1), (0,1)]⟩,
   ⟨2117, 2000, 28418751518, 28418751519, 807625437, 807625438, 56852811591, 56852811606, [(28418751518,28418751519), (22951706,22951707), (18536,18537), (14,15), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨8481689, 8468000, 807625437, 807625438, 652258, 652259, 1615251224, 1615251240, [(807625437,807625438), (526,527), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg02 : RegCert :=
  ⟨813, 992, 19464, 842116, 10656, 4779447, 6, 1, 1, 5683047964, 5683047965, 28357495, 28357496, 57283579, 138420390, 138420392, 237355336, 91665987, 2910181,
   ⟨19464, 15625, 109407506626, 109407506627, 11970002506, 11970002507, 219694409855, 219694409871, [(109407506626,109407506627), (1309608128,1309608129), (15676012,15676013), (187641,187642), (2246,2247), (26,27), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨122567, 62500, 324568939897, 324568939898, 105344996745, 105344996747, 673491262494, 673491262511, [(324568939897,324568939898), (34191713916,34191713918), (3601925991,3601925992), (379444881,379444882), (39972619,39972620), (4210915,4210916), (443598,443599), (46730,46731), (4922,4923), (518,519), (54,55), (5,6), (0,1), (0,1)]⟩,
   ⟨60067, 31250, 315571032775, 315571032776, 99585076726, 99585076728, 653441229689, 653441229708, [(315571032775,315571032776), (31426165511,31426165513), (3129577103,3129577104), (311659175,311659177), (31036602,31036604), (3090782,3090783), (307795,307796), (30651,30652), (3052,3053), (303,305), (30,31), (2,4), (0,1), (0,1)]⟩,
   ⟨666, 625, 31758326878, 31758326879, 1008591326, 1008591327, 63538020802, 63538020817, [(31758326878,31758326879), (32031173,32031174), (32306,32307), (32,33), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨834181, 832500, 1008591326, 1008591327, 1017256, 1017257, 2017183335, 2017183350, [(1008591326,1008591327), (1025,1026), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg03 : RegCert :=
  ⟨992, 1118, 20008, 838507, 10707, 4431359, 6, 1, 1, 5643279227, 5643279228, 29158122, 29158123, 58917735, 141485457, 141485459, 242365545, 98554307, 3363638,
   ⟨20008, 15625, 123003957006, 123003957007, 15129973439, 15129973440, 247259997949, 247259997966, [(123003957006,123003957007), (1861046602,1861046603), (28157585,28157586), (426023,426024), (6445,6446), (97,98), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨122499, 62500, 324320672003, 324320672004, 105183898288, 105183898290, 672936309936, 672936309953, [(324320672003,324320672004), (34113312576,34113312578), (3588171200,3588171201), (377417834,377417835), (39698279,39698280), (4175619,4175620), (439207,439208), (46197,46198), (4859,4860), (511,512), (53,54), (5,6), (0,1), (0,1)]⟩,
   ⟨59999, 31250, 315060986969, 315060986970, 99263425509, 99263425511, 652308519225, 652308519243, [(315060986969,315060986970), (31274032810,31274032812), (3104367626,3104367627), (308150164,308150165), (30588040,30588041), (3036273,3036274), (301390,301391), (29917,29918), (2969,2970), (294,295), (29,30), (2,3), (0,1), (0,1)]⟩,
   ⟨10707, 10000, 34143043415, 34143043416, 1165747413, 1165747414, 68312640180, 68312640195, [(34143043415,34143043416), (39802164,39802165), (46399,46400), (54,55), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨214639849, 214140000, 1165747413, 1165747414, 1358967, 1358968, 2331495882, 2331495897, [(1165747413,1165747414), (1584,1585), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg04 : RegCert :=
  ⟨1118, 1212, 20391, 835979, 10731, 4281207, 6, 1, 1, 5615923661, 5615923662, 29722066, 29722067, 60069364, 143630302, 143630304, 245866214, 101784524, 3587559,
   ⟨20391, 15625, 132330075521, 132330075522, 17511248887, 17511248888, 266221431405, 266221431421, [(132330075521,132330075522), (2317264887,2317264888), (40578202,40578203), (710574,710576), (12443,12444), (217,218), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨979609, 500000, 324145770943, 324145770944, 105070480820, 105070480821, 672545414031, 672545414048, [(324145770943,324145770944), (34058152008,34058152010), (3578506407,3578506408), (375995388,375995389), (39506016,39506017), (4150916,4150917), (436138,436139), (45825,45826), (4814,4815), (505,506), (53,54), (5,6), (0,1), (0,1)]⟩,
   ⟨479609, 250000, 314701435974, 314701435975, 99036993804, 99036993805, 651510270746, 651510270763, [(314701435974,314701435975), (31167084164,31167084166), (3086694321,3086694322), (305696926,305696927), (30275304,30275305), (2998375,2998376), (296950,296951), (29409,29410), (2912,2913), (288,289), (28,29), (2,3), (0,1), (0,1)]⟩,
   ⟨10731, 10000, 35261203029, 35261203030, 1243352439, 1243352440, 70551655949, 70551655964, [(35261203029,35261203030), (43842102,43842103), (54511,54512), (67,68), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨215154361, 214620000, 1243352439, 1243352440, 1545925, 1545926, 2486706159, 2486706174, [(1243352439,1243352440), (1922,1923), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg05 : RegCert :=
  ⟨1212, 1286, 20677, 834098, 10761, 4111434, 6, 1, 1, 5595829307, 5595829308, 30143327, 30143328, 60929927, 145225016, 145225018, 248466157, 105812151, 3876838,
   ⟨20677, 15625, 139165886177, 139165886178, 19367143875, 19367143876, 280149775792, 280149775810, [(139165886177,139165886178), (2695245740,2695245741), (52199212,52199213), (1010949,1010950), (19579,19580), (379,380), (7,8), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨979323, 500000, 324015106910, 324015106911, 104985789505, 104985789507, 672253418185, 672253418203, [(324015106910,324015106911), (34016981810,34016981812), (3571299691,3571299693), (374935717,374935718), (39362922,39362923), (4132547,4132548), (433858,433859), (45548,45550), (4781,4783), (501,503), (52,53), (5,6), (0,1), (0,1)]⟩,
   ⟨479323, 250000, 314432699914, 314432699915, 98867922775, 98867922776, 650913773792, 650913773809, [(314432699914,314432699915), (31087307893,31087307894), (3073537556,3073537557), (303874273,303874274), (30043418,30043419), (2970330,2970331), (293670,293671), (29034,29035), (2870,2871), (283,284), (27,29), (2,3), (0,1), (0,1)]⟩,
   ⟨10761, 10000, 36655267087, 36655267088, 1343608605, 1343608606, 73343394222, 73343394238, [(36655267087,36655267088), (49250332,49250333), (66173,66174), (88,89), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨215799121, 215220000, 1343608605, 1343608606, 1805284, 1805285, 2687218826, 2687218842, [(1343608605,1343608606), (2425,2426), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg06 : RegCert :=
  ⟨1286, 1346, 20902, 832623, 10778, 4019577, 6, 1, 1, 5580215197, 5580215198, 30474825, 30474826, 61607304, 146475498, 146475500, 250503189, 108089491, 4045354,
   ⟨20902, 15625, 144468475374, 144468475375, 20871140376, 20871140378, 290972652546, 290972652561, [(144468475374,144468475375), (3015221829,3015221830), (62931118,62931119), (1313444,1313445), (27413,27414), (572,573), (11,12), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨489549, 250000, 323912276265, 323912276266, 104919162715, 104919162716, 672023641235, 672023641254, [(323912276265,323912276266), (33984604818,33984604820), (3565636282,3565636283), (374103573,374103574), (39250633,39250634), (4118143,4118144), (432072,432073), (45332,45333), (4756,4757), (498,500), (52,53), (5,6), (0,1), (0,1)]⟩,
   ⟨239549, 125000, 314221133510, 314221133511, 98734920744, 98734920745, 650444251519, 650444251535, [(314221133510,314221133511), (31024598713,31024598714), (3063211295,3063211296), (302445924,302445925), (29861974,29861975), (2948419,2948420), (291111,291113), (28742,28744), (2837,2839), (280,281), (27,28), (2,3), (0,1), (0,1)]⟩,
   ⟨5389, 5000, 37443449802, 37443449803, 1402011933, 1402011934, 74921926515, 74921926530, [(37443449802,37443449803), (52496163,52496164), (73600,73601), (103,104), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54041321, 53890000, 1402011933, 1402011934, 1965637, 1965638, 2804025702, 2804025718, [(1402011933,1402011934), (2755,2756), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg07 : RegCert :=
  ⟨1346, 1395, 21084, 831432, 10780, 4005434, 6, 1, 1, 5567707592, 5567707593, 30743026, 30743027, 62155460, 147484386, 147484388, 252145583, 108357178, 4065397,
   ⟨21084, 15625, 148710125582, 148710125583, 22114701450, 22114701451, 299642263365, 299642263383, [(148710125582,148710125583), (3288680029,3288680031), (72728177,72728178), (1608361,1608362), (35568,35569), (786,787), (17,18), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨244729, 125000, 323829074808, 323829074809, 104865269691, 104865269692, 671837738581, 671837738598, [(323829074808,323829074809), (33958423263,33958423264), (3561059213,3561059214), (373431434,373431435), (39159988,39159989), (4106522,4106523), (430631,430632), (45158,45159), (4735,4736), (496,497), (52,53), (5,6), (0,1), (0,1)]⟩,
   ⟨119729, 62500, 314049904241, 314049904242, 98627342353, 98627342355, 650064298820, 650064298836, [(314049904241,314049904242), (30973907421,30973907423), (3054874171,3054874172), (301294120,301294121), (29715838,29715839), (2930794,2930795), (289056,289057), (28508,28509), (2811,2812), (277,278), (27,28), (2,3), (0,1), (0,1)]⟩,
   ⟨539, 500, 37536092396, 37536092397, 1408958232, 1408958233, 75107472484, 75107472499, [(37536092396,37536092397), (52886786,52886787), (74515,74516), (104,105), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨540521, 539000, 1408958232, 1408958233, 1985163, 1985164, 2817918328, 2817918344, [(1408958232,1408958233), (2797,2798), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg08 : RegCert :=
  ⟨1395, 1437, 21233, 830458, 10794, 3934011, 6, 1, 1, 5557547966, 5557547967, 30962634, 30962635, 62604380, 148308620, 148308622, 253486655, 110229592, 4206974,
   ⟨21233, 15625, 152151500352, 152151500353, 23150079059, 23150079060, 306684379572, 306684379587, [(152151500352,152151500353), (3522319262,3522319263), (81541969,81541970), (1887703,1887704), (43700,43701), (1011,1012), (23,24), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978767, 500000, 323760944083, 323760944084, 104821148913, 104821148915, 671685517819, 671685517835, [(323760944083,323760944084), (33936994131,33936994133), (3557314715,3557314716), (372881815,372881816), (39085900,39085901), (4097028,4097030), (429455,429456), (45015,45017), (4718,4719), (494,495), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨478767, 250000, 313909658368, 313909658369, 98539273616, 98539273618, 649753131133, 649753131150, [(313909658368,313909658369), (30932429716,30932429718), (3048059155,3048059156), (300353535,300353536), (29596619,29596620), (2916429,2916430), (287382,287383), (28318,28319), (2790,2791), (274,276), (26,28), (2,3), (0,1), (0,1)]⟩,
   ⟨5397, 5000, 38184091564, 38184091565, 1458024848, 1458024849, 76405331199, 76405331214, [(38184091564,38184091565), (55673354,55673355), (81173,81174), (118,119), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54127609, 53970000, 1458024848, 1458024849, 2125836, 2125837, 2916051762, 2916051777, [(1458024848,1458024849), (3099,3100), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg09 : RegCert :=
  ⟨1437, 1474, 21361, 829624, 10811, 3851772, 6, 1, 1, 5548877002, 5548877003, 31151317, 31151318, 62990141, 149015455, 149015457, 254636200, 112499976, 4381883,
   ⟨21361, 15625, 155085708105, 155085708106, 24051576858, 24051576859, 312694633847, 312694633863, [(155085708105,155085708106), (3730055828,3730055829), (89713724,89713725), (2157756,2157757), (51897,51898), (1248,1249), (30,31), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978639, 500000, 323702404711, 323702404712, 104783246815, 104783246817, 671554732481, 671554732497, [(323702404711,323702404712), (33918588967,33918588969), (3554099879,3554099880), (372410124,372410125), (39022341,39022343), (4088887,4088888), (428446,428447), (44893,44895), (4704,4705), (492,494), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨478639, 250000, 313789132890, 313789132891, 98463619919, 98463619921, 649485741959, 649485741976, [(313789132890,313789132891), (30896813915,30896813917), (3042212142,3042212143), (299547220,299547221), (29494503,29494504), (2904135,2904136), (285951,285952), (28155,28156), (2772,2773), (272,274), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨10811, 10000, 38969775599, 38969775600, 1518643410, 1518643411, 77979041314, 77979041330, [(38969775599,38969775600), (59181192,59181193), (89875,89876), (136,137), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨216877721, 216220000, 1518643410, 1518643411, 2306277, 2306278, 3037289154, 3037289170, [(1518643410,1518643411), (3502,3503), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg10 : RegCert :=
  ⟨1474, 1506, 21473, 828894, 10814, 3835638, 6, 1, 1, 5541332425, 5541332426, 31316435, 31316436, 63327767, 149633008, 149633010, 255640156, 112900261, 4413088,
   ⟨21473, 15625, 157636530271, 157636530272, 24849275675, 24849275677, 317924136358, 317924136373, [(157636530271,157636530272), (3917153597,3917153598), (97338429,97338430), (2418789,2418790), (60105,60106), (1493,1494), (37,38), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978527, 500000, 323651174445, 323651174446, 104750082719, 104750082721, 671440281278, 671440281295, [(323651174445,323651174446), (33902487295,33902487296), (3551288348,3551288349), (371997748,371997749), (38966794,38966795), (4081774,4081775), (427566,427567), (44787,44788), (4691,4692), (491,492), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨478527, 250000, 313683638355, 313683638356, 98397424971, 98397424973, 649251717765, 649251717783, [(313683638355,313683638356), (30865662269,30865662271), (3037101687,3037101688), (298842985,298842986), (29405380,29405381), (2893413,2893414), (284704,284705), (28014,28015), (2756,2757), (271,272), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨5407, 5000, 39108292495, 39108292496, 1529458541, 1529458542, 78256497962, 78256497978, [(39108292495,39108292496), (59814511,59814513), (91483,91484), (139,140), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54235649, 54070000, 1529458541, 1529458542, 2339243, 2339244, 3058919466, 3058919482, [(1529458541,1529458542), (3577,3578), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg11 : RegCert :=
  ⟨1506, 1535, 21570, 828263, 10828, 3771148, 6, 1, 1, 5534830013, 5534830014, 31459455, 31459456, 63620239, 150167157, 150167159, 256508229, 114766792, 4560059,
   ⟨4314, 3125, 159833310928, 159833310929, 25546687282, 25546687283, 322431264774, 322431264789, [(159833310928,159833310929), (4083211611,4083211612), (104312530,104312531), (2664839,2664840), (68077,68078), (1739,1740), (44,45), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨97843, 50000, 323606799104, 323606799105, 104721360426, 104721360427, 671341147780, 671341147795, [(323606799104,323606799105), (33888544245,33888544246), (3548854456,3548854457), (371640866,371640867), (38918737,38918738), (4075623,4075624), (426804,426805), (44695,44696), (4680,4681), (490,491), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨47843, 25000, 313592246338, 313592246339, 98340096963, 98340096964, 649048991830, 649048991849, [(313592246338,313592246339), (30838691911,30838691913), (3032679952,3032679953), (298234040,298234041), (29328364,29328365), (2884154,2884155), (283627,283629), (27891,27893), (2742,2744), (269,270), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨2707, 2500, 39754177069, 39754177070, 1580394594, 1580394595, 79550278755, 79550278770, [(39754177069,39754177070), (62827286,62827287), (99291,99292), (156,157), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13577849, 13535000, 1580394594, 1580394595, 2497647, 2497648, 3160791819, 3160791834, [(1580394594,1580394595), (3947,3948), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg12 : RegCert :=
  ⟨1535, 1561, 21658, 827691, 10832, 3751818, 6, 1, 1, 5528956165, 5528956166, 31589217, 31589218, 63885625, 150651190, 150651192, 257294621, 115299644, 4602456,
   ⟨21658, 15625, 161816377437, 161816377438, 26184540006, 26184540008, 326502705580, 326502705596, [(161816377437,161816377438), (4237087408,4237087409), (110946184,110946185), (2905074,2905075), (76068,76069), (1991,1992), (52,53), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨489171, 250000, 323566536024, 323566536025, 104695303234, 104695303236, 671251203728, 671251203745, [(323566536024,323566536025), (33875896605,33875896607), (3546647267,3546647268), (371317311,371317312), (38875178,38875179), (4070048,4070049), (426114,426116), (44612,44613), (4670,4671), (488,490), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨239171, 125000, 313509312932, 313509312933, 98288089295, 98288089296, 648865039961, 648865039977, [(313509312932,313509312933), (30814231344,30814231345), (3028671921,3028671923), (297682376,297682377), (29258631,29258633), (2875774,2875776), (282654,282655), (27781,27782), (2730,2731), (268,269), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨677, 625, 39938556067, 39938556068, 1595088260, 1595088261, 79919623173, 79919623188, [(39938556067,39938556068), (63705521,63705522), (101615,101616), (162,163), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨424477, 423125, 1595088260, 1595088261, 2544306, 2544307, 3190179225, 3190179240, [(1595088260,1595088261), (4058,4059), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg13 : RegCert :=
  ⟨1561, 1585, 21737, 827178, 10842, 3707306, 6, 1, 1, 5523703347, 5523703348, 31705717, 31705718, 64123911, 151085269, 151085271, 257999668, 116630912, 4709235,
   ⟨21737, 15625, 163588672983, 163588672984, 26761253928, 26761253929, 330143682065, 330143682080, [(163588672983,163588672984), (4377838017,4377838018), (117156434,117156435), (3135253,3135254), (83903,83904), (2245,2246), (60,61), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978263, 500000, 323530386676, 323530386677, 104671911102, 104671911104, 671170451608, 671170451625, [(323530386676,323530386677), (33864543872,33864543874), (3544666525,3544666526), (371027019,371027020), (38836107,38836108), (4065049,4065050), (425496,425497), (44537,44538), (4661,4662), (487,488), (50,52), (5,6), (0,1), (0,1)]⟩,
   ⟨478263, 250000, 313434844280, 313434844281, 98241401608, 98241401610, 648699872518, 648699872535, [(313434844280,313434844281), (30792278414,30792278416), (3025076590,3025076591), (297187764,297187765), (29196142,29196143), (2868269,2868271), (281782,281783), (27682,27683), (2719,2720), (267,268), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨5421, 5000, 40399193935, 40399193936, 1632094870, 1632094871, 80842387842, 80842387858, [(40399193935,40399193936), (65935317,65935318), (107612,107613), (175,176), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54387241, 54210000, 1632094870, 1632094871, 2663733, 2663734, 3264192638, 3264192653, [(1632094870,1632094871), (4347,4348), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg14 : RegCert :=
  ⟨1585, 1607, 21810, 826704, 10845, 3693110, 6, 1, 1, 5518866419, 5518866420, 31813378, 31813379, 64344135, 151486004, 151486006, 258650398, 117030053, 4741487,
   ⟨4362, 3125, 165219714171, 165219714172, 27297553950, 27297553952, 333496384588, 333496384603, [(165219714171,165219714172), (4510094061,4510094062), (123114535,123114536), (3360725,3360726), (91739,91740), (2504,2505), (68,69), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨97819, 50000, 323496979414, 323496979415, 104650295689, 104650295691, 671095826767, 671095826783, [(323496979414,323496979415), (33854054550,33854054551), (3542836818,3542836820), (370758920,370758921), (38800030,38800031), (4060434,4060435), (424925,424926), (44468,44469), (4653,4654), (486,488), (50,52), (5,6), (0,1), (0,1)]⟩,
   ⟨47819, 25000, 313366017110, 313366017111, 98198260679, 98198260681, 648547225184, 648547225199, [(313366017110,313366017111), (30771997836,30771997837), (3021756665,3021756666), (296731248,296731249), (29138492,29138493), (2861349,2861350), (280979,280980), (27591,27592), (2709,2710), (266,267), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨2169, 2000, 40537299112, 40537299113, 1643272619, 1643272620, 81119051282, 81119051297, [(40537299112,40537299113), (66613833,66613834), (109464,109465), (179,180), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨8704561, 8676000, 1643272619, 1643272620, 2700344, 2700345, 3286548196, 3286548211, [(1643272619,1643272620), (4437,4438), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg15 : RegCert :=
  ⟨1607, 1628, 21877, 826270, 10857, 3642035, 6, 1, 1, 5514441275, 5514441276, 31912197, 31912198, 64546288, 151853485, 151853487, 259246994, 118625513, 4871503,
   ⟨21877, 15625, 166711108740, 166711108741, 27792593777, 27792593778, 336563661008, 336563661023, [(166711108740,166711108741), (4633334123,4633334124), (128772373,128772374), (3578918,3578919), (99467,99468), (2764,2765), (76,77), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978123, 500000, 323466315049, 323466315050, 104630456971, 104630456973, 671027330569, 671027330585, [(323466315049,323466315050), (33844428358,33844428360), (3541158005,3541158006), (370512980,370512981), (38766942,38766943), (4056202,4056203), (424402,424403), (44405,44406), (4646,4647), (486,487), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨478123, 250000, 313302834823, 313302834824, 98158666308, 98158666309, 648407103696, 648407103712, [(313302834823,313302834824), (30753388416,30753388418), (3018711591,3018711592), (296312703,296312704), (29085659,29085660), (2855009,2855010), (280243,280244), (27508,27509), (2700,2701), (265,266), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨10857, 10000, 41089322529, 41089322530, 1688332425, 1688332426, 82224940253, 82224940268, [(41089322529,41089322530), (69372435,69372436), (117123,117124), (197,198), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨217874449, 217140000, 1688332425, 1688332426, 2850466, 2850467, 3376668058, 3376668073, [(1688332425,1688332426), (4812,4813), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg16 : RegCert :=
  ⟨1628, 1648, 21941, 825855, 10868, 3596402, 6, 1, 1, 5510226909, 5510226910, 32006598, 32006599, 64739415, 152204229, 152204231, 259816298, 120086470, 4992095,
   ⟨21941, 15625, 168130756535, 168130756536, 28267951293, 28267951294, 339484837032, 339484837050, [(168130756535,168130756536), (4752712036,4752712037), (134349432,134349433), (3797783,3797784), (107355,107356), (3034,3035), (85,86), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978059, 500000, 323437021120, 323437021121, 104611506630, 104611506632, 670961896983, 670961897001, [(323437021120,323437021121), (33835234079,33835234081), (3539554814,3539554815), (370278161,370278163), (38735356,38735357), (4052163,4052165), (423902,423904), (44345,44346), (4638,4640), (485,486), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨478059, 250000, 313242470733, 313242470734, 98120845470, 98120845472, 648273237967, 648273237983, [(313242470733,313242470734), (30735616065,30735616067), (3015804634,3015804635), (295913300,295913301), (29035263,29035264), (2848964,2848965), (279542,279543), (27428,27429), (2691,2692), (264,265), (25,27), (2,3), (0,1), (0,1)]⟩,
   ⟨2717, 2500, 41594786275, 41594786276, 1730126245, 1730126246, 83237598567, 83237598583, [(41594786275,41594786276), (71964231,71964232), (124507,124508), (215,216), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13632089, 13585000, 1730126245, 1730126246, 2993336, 2993337, 3460255942, 3460255957, [(1730126245,1730126246), (5178,5179), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg17 : RegCert :=
  ⟨1648, 1667, 22002, 825460, 10871, 3583258, 6, 1, 1, 5506221517, 5506221518, 32096579, 32096581, 64923514, 152538275, 152538278, 260358392, 120484656, 5025217,
   ⟨22002, 15625, 169479363223, 169479363224, 28723254558, 28723254559, 342261162691, 342261162707, [(169479363223,169479363224), (4867998892,4867998893), (139824771,139824772), (4016222,4016223), (115358,115359), (3313,3314), (95,96), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488999, 250000, 323409097982, 323409097983, 104593444657, 104593444659, 670899526610, 670899526631, [(323409097982,323409097983), (33826471591,33826471593), (3538027184,3538027185), (370054450,370054451), (38705269,38705270), (4048317,4048318), (423427,423428), (44287,44288), (4632,4633), (484,485), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨238999, 125000, 313184926332, 313184926333, 98084798081, 98084798083, 648145630514, 648145630530, [(313184926332,313184926333), (30718680261,30718680263), (3013035550,3013035551), (295532983,295532984), (28987292,28987294), (2843212,2843213), (278875,278876), (27353,27354), (2682,2684), (263,264), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨10871, 10000, 41732547554, 41732547555, 1741605525, 1741605526, 83513600225, 83513600242, [(41732547554,41732547555), (72681635,72681636), (126582,126583), (220,221), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨218178641, 217420000, 1741605525, 1741605526, 3033189, 3033190, 3483214571, 3483214586, [(1741605525,1741605526), (5282,5283), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg18 : RegCert :=
  ⟨1667, 1685, 22059, 825091, 10878, 3554685, 6, 1, 1, 5502488798, 5502488800, 32180666, 32180667, 65095561, 152850193, 152850195, 260864476, 121413330, 5102891,
   ⟨22059, 15625, 170735590701, 170735590702, 29150641932, 29150641933, 344848486254, 344848486272, [(170735590701,170735590702), (4977052069,4977052070), (145084262,145084263), (4229299,4229300), (123286,123287), (3593,3594), (104,105), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨977941, 500000, 323383003787, 323383003788, 104576567138, 104576567139, 670841242587, 670841242603, [(323383003787,323383003788), (33818284406,33818284408), (3536600089,3536600090), (369845496,369845497), (38677172,38677173), (4044725,4044726), (422983,422984), (44234,44235), (4625,4626), (483,484), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨477941, 250000, 313131146617, 313131146618, 98051114981, 98051114983, 648026376042, 648026376058, [(313131146617,313131146618), (30702858061,30702858062), (3010449465,3010449467), (295177926,295177927), (28942524,28942525), (2837846,2837847), (278253,278255), (27283,27284), (2675,2676), (262,263), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5439, 5000, 42053836574, 42053836575, 1768525170, 1768525171, 84157308004, 84157308020, [(42053836574,42053836575), (74373268,74373269), (131530,131531), (232,233), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54582721, 54390000, 1768525170, 1768525171, 3127681, 3127682, 3537054027, 3537054042, [(1768525170,1768525171), (5531,5532), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg19 : RegCert :=
  ⟨1685, 1702, 22114, 824735, 10873, 3573081, 6, 1, 1, 5498896185, 5498896186, 32261806, 32261807, 65261592, 153150958, 153150960, 261352383, 120750053, 5047354,
   ⟨22114, 15625, 171944142664, 171944142665, 29564788196, 29564788197, 347338696494, 347338696510, [(171944142664,171944142665), (5083492159,5083492160), (150292368,150292370), (4443362,4443363), (131367,131368), (3883,3884), (114,115), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488943, 250000, 323357823269, 323357823270, 104560281869, 104560281870, 670785000393, 670785000410, [(323357823269,323357823270), (33810385145,33810385146), (3535223400,3535223401), (369643955,369643956), (38650076,38650077), (4041262,4041263), (422555,422556), (44182,44183), (4619,4620), (482,484), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨238943, 125000, 313079245925, 313079245926, 98018614228, 98018614230, 647911292455, 647911292470, [(313079245925,313079245926), (30687593829,30687593830), (3007955421,3007955422), (294835622,294835623), (28899379,28899380), (2832677,2832678), (277655,277656), (27215,27216), (2667,2668), (261,262), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨10873, 10000, 41824366406, 41824366407, 1749277625, 1749277626, 83697559019, 83697559034, [(41824366406,41824366407), (73162428,73162429), (127981,127982), (223,224), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨218222129, 217460000, 1749277625, 1749277626, 3059972, 3059973, 3498558818, 3498558833, [(1749277625,1749277626), (5352,5353), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg20 : RegCert :=
  ⟨1702, 1719, 22166, 824399, 10885, 3525550, 6, 1, 1, 5495507739, 5495507740, 32338525, 32338526, 65418584, 153435133, 153435135, 261813297, 122341407, 5181108,
   ⟨22166, 15625, 173083538408, 173083538409, 29957911267, 29957911269, 349687387726, 349687387742, [(173083538408,173083538409), (5185221285,5185221286), (155338399,155338400), (4653613,4653615), (139412,139413), (4176,4177), (125,126), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488917, 250000, 323334014510, 323334014511, 104544884939, 104544884940, 670731823046, 670731823063, [(323334014510,323334014511), (33802917343,33802917345), (3533922104,3533922105), (369453479,369453480), (38624471,38624472), (4037990,4037991), (422151,422152), (44133,44134), (4613,4614), (482,483), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨238917, 125000, 313030168967, 313030168968, 97987886683, 97987886685, 647802473973, 647802473989, [(313030168967,313030168968), (30673164725,30673164726), (3005598589,3005598590), (294512253,294512255), (28858633,28858634), (2827796,2827797), (277089,277090), (27151,27152), (2660,2661), (260,261), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨2177, 2000, 42374910222, 42374910223, 1795633016, 1795633017, 84800601689, 84800601705, [(42374910222,42374910223), (76089787,76089788), (136629,136630), (245,246), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨8739329, 8708000, 1795633016, 1795633017, 3224297, 3224298, 3591269891, 3591269906, [(1795633016,1795633017), (5789,5790), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg21 : RegCert :=
  ⟨1719, 1735, 22218, 824063, 10878, 3551438, 6, 1, 1, 5492127234, 5492127235, 32415247, 32415248, 65575593, 153719127, 153719129, 262273842, 121413330, 5102891,
   ⟨22218, 15625, 174219802869, 174219802870, 30352539711, 30352539713, 352030575531, 352030575548, [(174219802869,174219802870), (5288013485,5288013486), (160504639,160504640), (4871723,4871724), (147869,147870), (4488,4489), (136,137), (4,5), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488891, 250000, 323310204076, 323310204077, 104529488059, 104529488061, 670678642873, 670678642891, [(323310204076,323310204077), (33795450116,33795450118), (3532621099,3532621100), (369263074,369263076), (38598880,38598881), (4034721,4034722), (421747,421748), (44084,44086), (4608,4609), (481,482), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨238891, 125000, 312981084995, 312981084996, 97957159564, 97957159566, 647693643647, 647693643665, [(312981084995,312981084996), (30658738083,30658738085), (3003242898,3003242899), (294189143,294189144), (28817932,28817933), (2822922,2822923), (276525,276526), (27087,27088), (2653,2654), (259,260), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5439, 5000, 42053836574, 42053836575, 1768525170, 1768525171, 84157308004, 84157308020, [(42053836574,42053836575), (74373268,74373269), (131530,131531), (232,233), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54582721, 54390000, 1768525170, 1768525171, 3127681, 3127682, 3537054027, 3537054042, [(1768525170,1768525171), (5531,5532), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg22 : RegCert :=
  ⟨1735, 1751, 22266, 823753, 10888, 3512112, 6, 1, 1, 5489013782, 5489013783, 32486072, 32486073, 65720539, 153981117, 153981119, 262698634, 122738971, 5214795,
   ⟨22266, 15625, 175265894275, 175265894276, 30718133696, 30718133697, 354188655678, 354188655694, [(175265894275,175265894276), (5383841172,5383841173), (165381552,165381553), (5080212,5080213), (156054,156055), (4793,4794), (147,148), (4,5), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488867, 250000, 323288223726, 323288223727, 104515275599, 104515275601, 670629550972, 670629550989, [(323288223726,323288223727), (33788557800,33788557802), (3531420430,3531420431), (369087379,369087380), (38575269,38575270), (4031704,4031705), (421374,421375), (44040,44041), (4602,4603), (480,482), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨238867, 125000, 312935770487, 312935770488, 97928796450, 97928796451, 647593174371, 647593174388, [(312935770487,312935770488), (30645423369,30645423371), (3001069427,3001069428), (293891117,293891118), (28780403,28780404), (2818430,2818431), (276005,276006), (27028,27029), (2646,2647), (259,260), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨1361, 1250, 42512447338, 42512447339, 1807308178, 1807308179, 85076172353, 85076172368, [(42512447338,42512447339), (76833093,76833094), (138861,138862), (250,251), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨3414821, 3402500, 1807308178, 1807308179, 3266362, 3266363, 3614620291, 3614620306, [(1807308178,1807308179), (5903,5904), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg23 : RegCert :=
  ⟨1751, 1767, 22315, 823437, 10892, 3496030, 6, 1, 1, 5485842383, 5485842384, 32558376, 32558377, 65868521, 154248408, 154248410, 263131955, 123268887, 5259867,
   ⟨4463, 3125, 176331049024, 176331049025, 31092638849, 31092638851, 356386902453, 356386902469, [(176331049024,176331049025), (5482597625,5482597626), (170468427,170468428), (5300313,5300314), (164800,164801), (5124,5125), (159,160), (4,5), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨195537, 100000, 323265783979, 323265783980, 104500767091, 104500767093, 670579433834, 670579433849, [(323265783979,323265783980), (33781522400,33781522401), (3530195004,3530195005), (368908085,368908087), (38551177,38551179), (4028627,4028628), (420994,420995), (43994,43995), (4597,4598), (480,481), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨95537, 50000, 312889505761, 312889505762, 97899842815, 97899842816, 647490601574, 647490601590, [(312889505761,312889505762), (30631833432,30631833433), (2998851678,2998851679), (293587107,293587109), (28742131,28742132), (2813850,2813851), (275475,275476), (26968,26970), (2640,2641), (258,259), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨2723, 2500, 42695768715, 42695768716, 1822928666, 1822928667, 85443481815, 85443481830, [(42695768715,42695768716), (77831340,77831341), (141880,141881), (258,259), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13664729, 13615000, 1822928666, 1822928667, 3323068, 3323069, 3645861370, 3645861385, [(1822928666,1822928667), (6057,6058), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg24 : RegCert :=
  ⟨1767, 1783, 22363, 823127, 10902, 3457927, 6, 1, 1, 5482742450, 5482742451, 32629207, 32629208, 66013497, 154510089, 154510091, 263556117, 124592825, 5373317,
   ⟨22363, 15625, 177371801621, 177371801622, 31460756010, 31460756011, 358535611816, 358535611832, [(177371801621,177371801622), (5580250973,5580250975), (175558914,175558915), (5523216,5523217), (173764,173765), (5466,5467), (171,172), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨977637, 500000, 323243800744, 323243800745, 104486554719, 104486554721, 670530337064, 670530337080, [(323243800744,323243800745), (33774631074,33774631075), (3528994837,3528994838), (368732512,368732513), (38527589,38527590), (4025615,4025616), (420622,420623), (43949,43950), (4592,4593), (479,480), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨477637, 250000, 312844179171, 312844179172, 97871480441, 97871480442, 647390111895, 647390111912, [(312844179171,312844179172), (30618522962,30618522964), (2996680171,2996680172), (293289524,293289525), (28704679,28704681), (2809369,2809370), (274957,274958), (26910,26911), (2633,2634), (257,258), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5451, 5000, 43153765189, 43153765190, 1862247449, 1862247451, 86361165645, 86361165660, [(43153765189,43153765190), (80362989,80362990), (149655,149656), (278,279), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54713401, 54510000, 1862247450, 1862247451, 3467965, 3467966, 3724499205, 3724499220, [(1862247450,1862247451), (6458,6459), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg25 : RegCert :=
  ⟨1783, 1799, 22412, 822811, 10902, 3456955, 6, 1, 1, 5479584792, 5479584793, 32701518, 32701519, 66161508, 154777065, 154777067, 263988794, 124592825, 5373317,
   ⟨22412, 15625, 178431527197, 178431527198, 31837809897, 31837809899, 360724334076, 360724334092, [(178431527197,178431527198), (5680869042,5680869043), (180866428,180866429), (5758390,5758391), (183334,183335), (5836,5837), (185,186), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨244397, 125000, 323221358051, 323221358052, 104472046300, 104472046301, 670480214954, 670480214970, [(323221358051,323221358052), (33767596683,33767596684), (3527769924,3527769925), (368553342,368553343), (38503521,38503522), (4022541,4022542), (420243,420244), (43903,43904), (4586,4587), (479,480), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨119397, 62500, 312797902109, 312797902110, 97842527563, 97842527565, 647287518266, 647287518283, [(312797902109,312797902110), (30604937358,30604937360), (2994464427,2994464428), (292985968,292985969), (28666487,28666488), (2804801,2804802), (274428,274429), (26850,26851), (2627,2628), (257,258), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5451, 5000, 43153765189, 43153765190, 1862247449, 1862247451, 86361165645, 86361165660, [(43153765189,43153765190), (80362989,80362990), (149655,149656), (278,279), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54713401, 54510000, 1862247450, 1862247451, 3467965, 3467966, 3724499205, 3724499220, [(1862247450,1862247451), (6458,6459), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg26 : RegCert :=
  ⟨1799, 1815, 22461, 822495, 10902, 3455982, 6, 1, 1, 5476434029, 5476434030, 32773833, 32773834, 66309534, 155043884, 155043886, 264421147, 124592825, 5373317,
   ⟨22461, 15625, 179488525967, 179488525968, 32216130953, 32216130955, 362908276289, 362908276304, [(179488525967,179488525968), (5782425857,5782425858), (186287388,186287389), (6001458,6001459), (193343,193344), (6228,6229), (200,201), (6,7), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨977539, 500000, 323198913869, 323198913870, 104457537926, 104457537927, 670430090331, 670430090348, [(323198913869,323198913870), (33760562803,33760562804), (3526545269,3526545270), (368374236,368374237), (38479465,38479466), (4019470,4019471), (419863,419865), (43857,43859), (4581,4582), (478,479), (49,51), (5,6), (0,1), (0,1)]⟩,
   ⟨477539, 250000, 312751618813, 312751618814, 97813575070, 97813575071, 647184914110, 647184914126, [(312751618813,312751618814), (30591353945,30591353946), (2992249695,2992249696), (292682640,292682641), (28628335,28628336), (2800239,2800240), (273901,273902), (26791,26792), (2620,2621), (256,257), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5451, 5000, 43153765189, 43153765190, 1862247449, 1862247451, 86361165645, 86361165660, [(43153765189,43153765190), (80362989,80362990), (149655,149656), (278,279), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54713401, 54510000, 1862247450, 1862247451, 3467965, 3467966, 3724499205, 3724499220, [(1862247450,1862247451), (6458,6459), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg27 : RegCert :=
  ⟨1815, 1831, 22509, 822186, 10906, 3440416, 6, 1, 1, 5473354225, 5473354226, 32844675, 32844676, 66454555, 155305104, 155305106, 264844365, 125122060, 5419005,
   ⟨22509, 15625, 180521319557, 180521319558, 32587946814, 32587946815, 365043033605, 365043033622, [(180521319557,180521319558), (5882819160,5882819161), (191708997,191708998), (6247402,6247403), (203590,203591), (6634,6635), (216,217), (7,8), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨977491, 500000, 323176926289, 323176926290, 104443325685, 104443325687, 670380986229, 670380986245, [(323176926289,323176926290), (33753672966,33753672968), (3525345858,3525345859), (368198845,368198846), (38455911,38455912), (4016463,4016464), (419492,419493), (43813,43814), (4575,4577), (477,479), (49,51), (5,6), (0,1), (0,1)]⟩,
   ⟨477491, 250000, 312706274029, 312706274030, 97785213817, 97785213818, 647084393707, 647084393723, [(312706274029,312706274030), (30578049867,30578049869), (2990081144,2990081145), (292385723,292385725), (28591000,28591001), (2795777,2795778), (273385,273386), (26733,26734), (2614,2615), (255,256), (24,26), (2,3), (0,1), (0,1)]⟩,
   ⟨5453, 5000, 43336841098, 43336841099, 1878081796, 1878081797, 86728003508, 86728003524, [(43336841098,43336841099), (81390132,81390133), (152857,152858), (287,288), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54735209, 54530000, 1878081796, 1878081797, 3527191, 3527192, 3756168008, 3756168023, [(1878081796,1878081797), (6624,6625), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg28 : RegCert :=
  ⟨1831, 1848, 22558, 821870, 10919, 3392845, 6, 1, 1, 5470217026, 5470217027, 32916997, 32916998, 66602611, 155571611, 155571613, 265276079, 126840735, 5568706,
   ⟨22558, 15625, 181572951313, 181572951314, 32968736648, 32968736649, 367217574589, 367217574607, [(181572951313,181572951314), (5986230814,5986230815), (197358467,197358468), (6506659,6506660), (214516,214517), (7072,7073), (233,234), (7,8), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488721, 250000, 323154479160, 323154479161, 104428817401, 104428817402, 670330856632, 670330856647, [(323154479160,323154479161), (33746640096,33746640097), (3524121716,3524121717), (368019863,368019864), (38431879,38431880), (4013395,4013396), (419114,419115), (43767,43768), (4570,4571), (477,478), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨238721, 125000, 312659978390, 312659978391, 97756262086, 97756262088, 646981768705, 646981768723, [(312659978390,312659978391), (30564470791,30564470793), (2987868417,2987868418), (292082848,292082849), (28552927,28552928), (2791227,2791228), (272859,272861), (26673,26674), (2607,2608), (254,255), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10919, 10000, 43931354271, 43931354272, 1929963888, 1929963889, 87919298036, 87919298051, [(43931354271,43931354272), (84785927,84785928), (163633,163634), (315,316), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219224561, 218380000, 1929963888, 1929963889, 3724760, 3724761, 3859932568, 3859932583, [(1929963888,1929963889), (7188,7189), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg29 : RegCert :=
  ⟨1848, 1865, 22610, 821536, 10913, 3413171, 6, 1, 1, 5466895197, 5466895198, 32993750, 32993751, 66759749, 155854261, 155854263, 265733875, 126047755, 5499383,
   ⟨4522, 3125, 182686020661, 182686020662, 33374182144, 33374182146, 369520090662, 369520090679, [(182686020661,182686020662), (6096996528,6096996530), (203482272,203482273), (6791054,6791055), (226645,226646), (7564,7565), (252,253), (8,9), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨97739, 50000, 323130656089, 323130656090, 104413420904, 104413420906, 670277655129, 670277655146, [(323130656089,323130656090), (33739177201,33739177202), (3522822910,3522822911), (367829991,367829992), (38406387,38406388), (4010142,4010143), (418712,418713), (43719,43720), (4564,4565), (476,477), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨47739, 25000, 312610841501, 312610841502, 97725538223, 97725538225, 646872849021, 646872849036, [(312610841501,312610841502), (30550062740,30550062741), (2985521324,2985521325), (291761678,291761679), (28512567,28512568), (2786405,2786407), (272302,272304), (26610,26612), (2600,2601), (254,255), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10913, 10000, 43657055420, 43657055421, 1905938487, 1905938489, 87369646135, 87369646151, [(43657055420,43657055421), (83207662,83207663), (158588,158589), (302,303), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219093569, 218260000, 1905938487, 1905938488, 3632601, 3632602, 3811881589, 3811881604, [(1905938487,1905938488), (6923,6924), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg30 : RegCert :=
  ⟨1865, 1883, 22661, 821208, 10927, 3362827, 6, 1, 1, 5463644662, 5463644664, 33069032, 33069033, 66913882, 156131306, 156131308, 266182515, 127897364, 5661750,
   ⟨22661, 15625, 183774747949, 183774747950, 33773157983, 33773157985, 371773189625, 371773189642, [(183774747949,183774747950), (6206653595,6206653597), (209618292,209618293), (7079471,7079472), (239096,239097), (8075,8076), (272,273), (9,10), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨977339, 500000, 323107289525, 323107289526, 104398320544, 104398320545, 670225473981, 670225473999, [(323107289525,323107289526), (33731858381,33731858383), (3521549363,3521549365), (367643839,367643840), (38381399,38381400), (4006953,4006954), (418319,418320), (43671,43672), (4559,4560), (475,477), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨477339, 250000, 312562642729, 312562642730, 97695405629, 97695405631, 646766012421, 646766012437, [(312562642729,312562642730), (30535934165,30535934167), (2983220474,2983220475), (291446934,291446935), (28473026,28473027), (2781683,2781684), (271757,271758), (26549,26550), (2593,2594), (253,254), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10927, 10000, 44296841401, 44296841402, 1962210158, 1962210159, 88651697592, 88651697608, [(44296841401,44296841402), (86919712,86919713), (170554,170555), (334,335), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219399329, 218540000, 1962210158, 1962210159, 3850268, 3850269, 3924425352, 3924425368, [(1962210158,1962210159), (7555,7556), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg31 : RegCert :=
  ⟨1883, 1902, 22716, 820854, 10936, 3330833, 6, 1, 1, 5460147372, 5460147373, 33150222, 33150223, 67080122, 156429889, 156429891, 266665954, 129085148, 5767259,
   ⟨22716, 15625, 184945619571, 184945619572, 34204882198, 34204882199, 374197326387, 374197326403, [(184945619571,184945619572), (6326043130,6326043131), (216381560,216381561), (7401305,7401306), (253160,253161), (8659,8660), (296,297), (10,11), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨244321, 125000, 323082088481, 323082088482, 104382035897, 104382035898, 670169197146, 670169197163, [(323082088481,323082088482), (33723966157,33723966158), (3520176245,3520176247), (367443163,367443164), (38354465,38354466), (4003517,4003518), (417895,417896), (43620,43621), (4553,4554), (475,476), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨119321, 62500, 312510656084, 312510656085, 97662910166, 97662910167, 646650783688, 646650783704, [(312510656084,312510656085), (30520700131,30520700132), (2980740395,2980740396), (291107781,291107782), (28430433,28430434), (2776598,2776599), (271170,271171), (26483,26484), (2586,2587), (252,253), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨1367, 1250, 44707680550, 44707680551, 1998776700, 1998776701, 89475006426, 89475006442, [(44707680550,44707680551), (89360670,89360671), (178612,178613), (357,358), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨3431189, 3417500, 1998776700, 1998776701, 3995108, 3995109, 3997558723, 3997558738, [(1998776700,1998776701), (7985,7986), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg32 : RegCert :=
  ⟨1902, 1922, 22774, 820481, 10938, 3322935, 6, 1, 1, 5456468482, 5456468483, 33235846, 33235847, 67255450, 156744546, 156744548, 267175326, 129348967, 5790825,
   ⟨22774, 15625, 186176723352, 186176723353, 34661772318, 34661772319, 376747338761, 376747338777, [(186176723352,186176723353), (6453215195,6453215196), (223679875,223679876), (7753140,7753141), (268737,268738), (9314,9315), (322,323), (11,12), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488613, 250000, 323055510802, 323055510803, 104364863059, 104364863061, 670109847230, 670109847247, [(323055510802,323055510803), (33715644145,33715644147), (3518728584,3518728585), (367231626,367231627), (38326078,38326079), (3999895,3999896), (417448,417449), (43566,43568), (4546,4547), (474,475), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨238613, 125000, 312455825286, 312455825287, 97628642755, 97628642756, 646529255362, 646529255378, [(312455825286,312455825287), (30504638143,30504638144), (2978126419,2978126420), (290750440,290750441), (28385570,28385571), (2771244,2771245), (270552,270553), (26413,26414), (2578,2579), (251,252), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨5469, 5000, 44798930174, 44798930175, 2006944144, 2006944145, 89657871927, 89657871943, [(44798930174,44798930175), (89908950,89908951), (180442,180443), (362,363), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54909961, 54690000, 2006944144, 2006944145, 4027824, 4027825, 4013893676, 4013893692, [(2006944144,2006944145), (8083,8084), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg33 : RegCert :=
  ⟨1922, 1943, 22834, 820096, 10946, 3294923, 6, 1, 1, 5452672580, 5452672581, 33324428, 33324429, 67436847, 157069823, 157069825, 267701793, 130403761, 5885526,
   ⟨22834, 15625, 187446371460, 187446371461, 35136142173, 35136142174, 379378457626, 379378457642, [(187446371460,187446371461), (6586142357,6586142358), (231411634,231411635), (8130912,8130913), (285688,285689), (10037,10039), (352,353), (12,13), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488583, 250000, 323028014454, 323028014455, 104347098122, 104347098123, 670048447062, 670048447077, [(323028014454,323028014455), (33707035920,33707035921), (3517231384,3517231385), (367012888,367012889), (38296729,38296730), (3996152,3996153), (416986,416987), (43511,43512), (4540,4541), (473,474), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨238583, 125000, 312399094567, 312399094568, 97593194286, 97593194287, 646403520866, 646403520882, [(312399094567,312399094568), (30488025530,30488025532), (2975423798,2975423800), (290381112,290381113), (28339220,28339221), (2765715,2765716), (269914,269916), (26341,26342), (2570,2571), (250,251), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨5473, 5000, 45163754416, 45163754417, 2039764712, 2039764714, 90388999726, 90388999741, [(45163754416,45163754417), (92123432,92123433), (187910,187911), (383,384), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨54953729, 54730000, 2039764712, 2039764713, 4160640, 4160641, 4079535081, 4079535096, [(2039764712,2039764713), (8486,8487), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg34 : RegCert :=
  ⟨1943, 1965, 22898, 819685, 10941, 3310448, 6, 1, 1, 5448634596, 5448634597, 33418921, 33418922, 67630361, 157416529, 157416531, 268262831, 129744605, 5826256,
   ⟨22898, 15625, 188796303506, 188796303507, 35644044217, 35644044218, 382177374872, 382177374888, [(188796303506,188796303507), (6729463790,6729463791), (239865304,239865305), (8549769,8549770), (304748,304749), (10862,10863), (387,388), (13,14), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488551, 250000, 322998682555, 322998682556, 104328148932, 104328148933, 669982949392, 669982949408, [(322998682555,322998682556), (33697854658,33697854659), (3515634799,3515634800), (366779670,366779672), (38265444,38265445), (3992162,3992164), (416494,416496), (43452,43453), (4533,4534), (472,474), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨238551, 125000, 312338571479, 312338571480, 97555383233, 97555383235, 646269386638, 646269386653, [(312338571479,312338571480), (30470309039,30470309040), (2972542675,2972542676), (289987539,289987540), (28289845,28289846), (2759826,2759827), (269235,269236), (26265,26266), (2562,2563), (249,251), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10941, 10000, 44935771930, 44935771931, 2019223598, 2019223600, 89932107498, 89932107513, [(44935771930,44935771931), (90735371,90735372), (183215,183216), (369,370), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219705481, 218820000, 2019223599, 2019223600, 4077263, 4077264, 4038452686, 4038452701, [(2019223599,2019223600), (8232,8233), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg35 : RegCert :=
  ⟨1965, 1989, 22965, 819256, 10951, 3275899, 6, 1, 1, 5444419406, 5444419407, 33517850, 33517851, 67832975, 157779204, 157779206, 268849590, 131062616, 5945066,
   ⟨4593, 3125, 190204716247, 190204716248, 36177834082, 36177834083, 385099122150, 385099122166, [(190204716247,190204716248), (6881194665,6881194667), (248946718,248946719), (9006353,9006354), (325830,325831), (11787,11788), (426,427), (15,16), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨195407, 100000, 322967972999, 322967973000, 104308311583, 104308311584, 669914376920, 669914376939, [(322967972999,322967973000), (33688243958,33688243960), (3513963847,3513963848), (366535635,366535636), (38232713,38232714), (3987989,3987990), (415980,415981), (43390,43391), (4525,4527), (471,473), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨95407, 50000, 312275199955, 312275199956, 97515800506, 97515800508, 646128945587, 646128945605, [(312275199955,312275199956), (30451766101,30451766103), (2969528348,2969528349), (289575933,289575935), (28238228,28238230), (2753673,2753674), (268526,268527), (26185,26186), (2553,2554), (248,250), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10951, 10000, 45391628084, 45391628085, 2060399900, 2060399901, 90845683296, 90845683312, [(45391628084,45391628085), (93524905,93524907), (192698,192699), (397,398), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219924401, 219020000, 2060399900, 2060399901, 4245247, 4245248, 4120805630, 4120805646, [(2060399900,2060399901), (8746,8747), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg36 : RegCert :=
  ⟨1989, 2015, 23038, 818788, 10955, 3261419, 6, 1, 1, 5439840712, 5439840713, 33625646, 33625647, 68053765, 158174028, 158174030, 269488221, 131589484, 5992894,
   ⟨23038, 15625, 191733698885, 191733698886, 36761811288, 36761811289, 388272830878, 388272830894, [(191733698885,191733698886), (7048478055,7048478057), (259114820,259114821), (9525530,9525531), (350175,350176), (12873,12874), (473,474), (17,18), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488481, 250000, 322934510163, 322934510164, 104286697854, 104286697855, 669839658281, 669839658298, [(322934510163,322934510164), (33677773687,33677773689), (3512143808,3512143810), (366269880,366269881), (38197076,38197077), (3983446,3983448), (415420,415421), (43322,43323), (4517,4519), (471,472), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨238481, 125000, 312206140073, 312206140074, 97472673899, 97472673900, 645975905278, 645975905294, [(312206140073,312206140074), (30431567280,30431567282), (2966246233,2966246234), (289127951,289127952), (28182074,28182075), (2746982,2746983), (267755,267756), (26098,26099), (2543,2544), (247,248), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨2191, 2000, 45573848723, 45573848724, 2076975687, 2076975688, 91210880050, 91210880066, [(45573848723,45573848724), (94655775,94655776), (196597,196598), (408,409), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨8800481, 8764000, 2076975687, 2076975688, 4313828, 4313829, 4153957346, 4153957362, [(2076975687,2076975688), (8959,8960), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg37 : RegCert :=
  ⟨2015, 2044, 23117, 818282, 10971, 3208603, 6, 1, 1, 5434902004, 5434902006, 33742312, 33742313, 68292741, 158600920, 158600922, 270178554, 133695032, 6185936,
   ⟨23117, 15625, 193381859480, 193381859481, 37396543575, 37396543577, 391696081971, 391696081989, [(193381859480,193381859481), (7231813134,7231813136), (270444814,270444816), (10113701,10113702), (378217,378218), (14144,14145), (528,529), (19,20), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨976883, 500000, 322898293229, 322898293230, 104263307770, 104263307771, 669758792092, 669758792108, [(322898293229,322898293230), (33666444125,33666444126), (3510174825,3510174826), (365982438,365982439), (38158539,38158540), (3978535,3978536), (414815,414816), (43249,43251), (4509,4510), (470,471), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨476883, 250000, 312131388407, 312131388408, 97426003628, 97426003630, 645810259913, 645810259930, [(312131388407,312131388408), (30409713779,30409713781), (2962696884,2962696886), (288643717,288643718), (28121403,28121404), (2739755,2739757), (266923,266924), (26005,26006), (2533,2534), (246,247), (23,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10971, 10000, 46302036145, 46302036146, 2143878551, 2143878552, 92670334839, 92670334855, [(46302036145,46302036146), (99265942,99265943), (212814,212815), (456,457), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨220362841, 219420000, 2143878551, 2143878552, 4596215, 4596216, 4287763670, 4287763686, [(2143878551,2143878552), (9853,9854), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg38 : RegCert :=
  ⟨2044, 2076, 23205, 817719, 10974, 3197553, 6, 1, 1, 5429420492, 5429420493, 33872279, 33872280, 68558989, 159075975, 159075977, 270946572, 134089480, 6222439,
   ⟨4641, 3125, 195209889260, 195209889261, 38106900864, 38106900866, 395495577064, 395495577082, [(195209889260,195209889261), (7438843897,7438843899), (283471286,283471288), (10802212,10802213), (411638,411639), (15686,15687), (597,598), (22,23), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨195359, 100000, 322857945754, 322857945755, 104237253136, 104237253138, 669668705600, 669668705617, [(322857945754,322857945755), (33653825418,33653825420), (3507982319,3507982320), (365662440,365662442), (38115648,38115649), (3973070,3973071), (414141,414143), (43168,43170), (4499,4500), (468,470), (48,49), (5,6), (0,1), (0,1)]⟩,
   ⟨95359, 50000, 312048101596, 312048101597, 97374017709, 97374017711, 645625711248, 645625711265, [(312048101596,312048101597), (30385377370,30385377372), (2958746274,2958746275), (288105012,288105013), (28053942,28053943), (2731725,2731726), (265999,266000), (25901,25902), (2522,2523), (245,246), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨5487, 5000, 46438447601, 46438447602, 2156529415, 2156529416, 92943745638, 92943745656, [(46438447601,46438447602), (100145878,100145879), (215967,215968), (465,466), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨55107169, 54870000, 2156529415, 2156529416, 4650619, 4650620, 4313065516, 4313065531, [(2156529415,2156529416), (10029,10030), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg39 : RegCert :=
  ⟨2076, 2112, 23302, 817099, 10985, 3161698, 6, 1, 1, 5423402403, 5423402404, 34015552, 34015553, 68852523, 159599044, 159599046, 271791966, 135534869, 6357111,
   ⟨23302, 15625, 197215300434, 197215300435, 38893874725, 38893874726, 399666998170, 399666998188, [(197215300434,197215300435), (7670467188,7670467190), (298334189,298334190), (11603372,11603373), (451300,451301), (17552,17553), (682,683), (26,27), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨488349, 250000, 322813466260, 322813466261, 104208533998, 104208534000, 669569396310, 669569396326, [(322813466260,322813466261), (33639918073,33639918075), (3505566546,3505566547), (365309950,365309951), (38068414,38068415), (3967053,3967054), (413400,413401), (43079,43080), (4489,4490), (467,468), (48,49), (5,6), (0,1), (0,1)]⟩,
   ⟨238349, 125000, 311956273445, 311956273446, 97316716541, 97316716543, 645422248823, 645422248838, [(311956273445,311956273446), (30358560236,30358560237), (2954395401,2954395402), (287512059,287512060), (27979729,27979730), (2722895,2722896), (264983,264984), (25787,25788), (2509,2510), (244,245), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨2197, 2000, 46938289254, 46938289255, 2203202998, 2203202999, 93945612840, 93945612856, [(46938289254,46938289255), (103414579,103414580), (227843,227844), (501,502), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨8826809, 8788000, 2203202998, 2203202999, 4854103, 4854104, 4406413125, 4406413140, [(2203202998,2203202999), (10694,10695), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg40 : RegCert :=
  ⟨2112, 2153, 23412, 816397, 10990, 3144477, 6, 1, 1, 5416608005, 5416608007, 34178044, 34178045, 69185469, 160191494, 160191496, 272749182, 136191386, 6418755,
   ⟨23412, 15625, 199477418859, 199477418860, 39791240634, 39791240636, 404376515801, 404376515818, [(199477418859,199477418860), (7937453974,7937453976), (315841141,315841142), (12567710,12567711), (500084,500085), (19898,19900), (791,792), (31,32), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨244147, 125000, 322763018526, 322763018527, 104175966128, 104175966129, 669456765594, 669456765611, [(322763018526,322763018527), (33624149285,33624149286), (3502828236,3502828238), (364910515,364910516), (38014905,38014906), (3960239,3960240), (412561,412562), (42978,42980), (4477,4478), (466,467), (48,49), (5,6), (0,1), (0,1)]⟩,
   ⟨119147, 62500, 311852108760, 311852108761, 97251737738, 97251737739, 645191468134, 645191468149, [(311852108760,311852108761), (30328159494,30328159495), (2949466213,2949466214), (286840714,286840715), (27895757,27895758), (2712910,2712911), (263835,263836), (25658,25659), (2495,2496), (242,243), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨1099, 1000, 47165316817, 47165316818, 2224567110, 2224567111, 94400675418, 94400675434, [(47165316817,47165316818), (104922412,104922413), (233406,233407), (519,520), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨2207801, 2198000, 2224567110, 2224567111, 4948698, 4948699, 4449141558, 4449141574, [(2224567110,2224567111), (11008,11009), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg41 : RegCert :=
  ⟨2153, 2200, 23536, 815606, 10998, 3118212, 6, 1, 1, 5408987038, 5408987039, 34361238, 34361239, 69560882, 160858430, 160858432, 273826351, 137241191, 6517943,
   ⟨23536, 15625, 202012206021, 202012206022, 40808931381, 40808931382, 409658968232, 409658968248, [(202012206021,202012206022), (8243902253,8243902254), (336424841,336424842), (13729138,13729139), (560271,560272), (22864,22865), (933,934), (38,39), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨61029, 31250, 322706141158, 322706141159, 104139253541, 104139253542, 669329784848, 669329784864, [(322706141158,322706141159), (33606376653,33606376654), (3499742978,3499742979), (364460621,364460622), (37954657,37954658), (3952569,3952570), (411617,411618), (42865,42866), (4463,4465), (464,465), (48,49), (4,6), (0,1), (0,1)]⟩,
   ⟨29779, 15625, 311734648929, 311734648930, 97178491342, 97178491344, 644931251478, 644931251495, [(311734648929,311734648930), (30293902881,30293902883), (2943915778,2943915780), (286085293,286085295), (27801337,27801338), (2701691,2701693), (262546,262547), (25513,25514), (2479,2480), (240,242), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨5499, 5000, 47528336032, 47528336033, 2258942725, 2258942727, 95128345089, 95128345105, [(47528336032,47528336033), (107363788,107363790), (242528,242529), (547,548), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨55239001, 54990000, 2258942725, 2258942726, 5102822, 5102823, 4517893134, 4517893149, [(2258942725,2258942726), (11526,11527), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg42 : RegCert :=
  ⟨2200, 2256, 23679, 814695, 11018, 3057274, 6, 1, 1, 5400248034, 5400248035, 34572532, 34572533, 69993940, 161626362, 161626364, 275066114, 139862368, 6768901,
   ⟨23679, 15625, 204915530225, 204915530226, 41990374527, 41990374528, 415716383765, 415716383781, [(204915530225,204915530226), (8604479860,8604479861), (361305331,361305332), (15171346,15171347), (637050,637051), (26749,26751), (1123,1124), (47,48), (1,3), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨976321, 500000, 322640536848, 322640536849, 104096916017, 104096916019, 669183327353, 669183327370, [(322640536848,322640536849), (33585884867,33585884869), (3496187036,3496187037), (363942288,363942289), (37885269,37885270), (3943739,3943740), (410531,410532), (42735,42736), (4448,4449), (463,464), (48,49), (4,6), (0,1), (0,1)]⟩,
   ⟨476321, 250000, 311599141426, 311599141427, 97094024937, 97094024939, 644631078825, 644631078843, [(311599141426,311599141427), (30254414807,30254414809), (2937522905,2937522906), (285215922,285215923), (27692761,27692762), (2688801,2688802), (261066,261067), (25347,25349), (2461,2462), (238,240), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨5509, 5000, 48434675040, 48434675041, 2345917746, 2345917747, 96945206053, 96945206069, [(48434675040,48434675041), (113623763,113623764), (266552,266553), (625,626), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨55349081, 55090000, 2345917746, 2345917747, 5503330, 5503331, 4691844098, 4691844114, [(2345917746,2345917747), (12910,12911), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg43 : RegCert :=
  ⟨2256, 2323, 23849, 813613, 11028, 3025990, 6, 1, 1, 5389927415, 5389927416, 34823760, 34823761, 70508933, 162537627, 162537629, 276536556, 141171172, 6895975,
   ⟨23849, 15625, 208339666616, 208339666617, 43405416685, 43405416687, 422870092108, 422870092125, [(208339666616,208339666617), (9043070041,9043070042), (392518223,392518224), (17037417,17037418), (739516,739517), (32099,32100), (1393,1394), (60,61), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨976151, 500000, 322562529172, 322562529173, 104046585225, 104046585227, 669009189132, 669009189148, [(322562529172,322562529173), (33561529681,33561529683), (3491962558,3491962559), (363326779,363326781), (37802910,37802911), (3933263,3933264), (409242,409243), (42580,42581), (4430,4431), (460,462), (47,49), (4,6), (0,1), (0,1)]⟩,
   ⟨476151, 250000, 311437979153, 311437979154, 96993614858, 96993614860, 644274112947, 644274112964, [(311437979153,311437979154), (30207495402,30207495403), (2929934174,2929934176), (284184906,284184908), (27564121,27564122), (2673543,2673544), (259316,259317), (25151,25153), (2439,2440), (236,237), (22,23), (2,3), (0,1), (0,1)]⟩,
   ⟨2757, 2500, 48887198021, 48887198022, 2389958130, 2389958131, 97852400164, 97852400179, [(48887198021,48887198022), (116838356,116838357), (279238,279239), (667,668), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13851049, 13785000, 2389958130, 2389958131, 5711899, 5711900, 4779925360, 4779925376, [(2389958130,2389958131), (13651,13652), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg44 : RegCert :=
  ⟨2323, 2406, 24053, 812318, 11049, 2964826, 6, 1, 1, 5377639345, 5377639346, 35125292, 35125293, 71127167, 163628782, 163628784, 278296242, 143915803, 7166275,
   ⟨24053, 15625, 212409899692, 212409899693, 45117965487, 45117965488, 431387533270, 431387533285, [(212409899692,212409899693), (9583502523,9583502524), (432388136,432388137), (19508472,19508474), (880182,880183), (39712,39713), (1791,1792), (80,81), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨975947, 500000, 322468896240, 322468896241, 103986189042, 103986189043, 668800183230, 668800183246, [(322468896240,322468896241), (33532311604,33532311606), (3486897293,3486897294), (362589161,362589162), (37704265,37704266), (3920722,3920723), (407700,407702), (42395,42396), (4408,4409), (458,459), (47,48), (4,5), (0,1), (0,1)]⟩,
   ⟨475947, 250000, 311244484790, 311244484791, 96873129312, 96873129313, 643845585625, 643845585642, [(311244484790,311244484791), (30151227222,30151227224), (2920843733,2920843734), (282951272,282951273), (27410375,27410376), (2655328,2655329), (257229,257231), (24918,24919), (2413,2414), (233,234), (22,23), (2,3), (0,1), (0,1)]⟩,
   ⟨11049, 10000, 49836096726, 49836096727, 2483636536, 2483636537, 99754833134, 99754833149, [(49836096726,49836096727), (123774750,123774751), (307411,307412), (763,764), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨222080401, 220980000, 2483636536, 2483636537, 6168450, 6168451, 4967283285, 4967283300, [(2483636536,2483636537), (15320,15321), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg45 : RegCert :=
  ⟨2406, 2512, 24305, 810722, 11080, 2879687, 6, 1, 1, 5362603055, 5362603056, 35497859, 35497860, 71891234, 164973150, 164973152, 280462736, 147957881, 7573766,
   ⟨4861, 3125, 217380415727, 217380415728, 47254245141, 47254245143, 441809894870, 441809894886, [(217380415727,217380415728), (10272147453,10272147455), (485402573,485402574), (22937332,22937333), (1083886,1083887), (51218,51219), (2420,2421), (114,115), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨195139, 100000, 322353196290, 322353196291, 103911583158, 103911583160, 668541939146, 668541939162, [(322353196290,322353196291), (33496230962,33496230964), (3480646389,3480646390), (361679476,361679477), (37582686,37582688), (3905276,3905277), (405803,405804), (42167,42168), (4381,4382), (455,456), (47,48), (4,5), (0,1), (0,1)]⟩,
   ⟨95139, 50000, 311005312149, 311005312150, 96724304184, 96724304186, 643315974690, 643315974705, [(311005312149,311005312150), (30081772415,30081772416), (2909638505,2909638506), (281432759,281432760), (27221387,27221388), (2632969,2632970), (254672,254673), (24632,24634), (2382,2383), (230,231), (22,23), (2,3), (0,1), (0,1)]⟩,
   ⟨277, 250, 51233396584, 51233396585, 2624860925, 2624860926, 102556588321, 102556588337, [(51233396584,51233396585), (134480540,134480541), (352992,352993), (926,927), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨139229, 138500, 2624860925, 2624860926, 6889894, 6889895, 5249733906, 5249733922, [(2624860925,2624860926), (18085,18086), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg46 : RegCert :=
  ⟨2512, 2652, 24627, 808688, 11107, 2807773, 6, 1, 1, 5343615296, 5343615297, 35974058, 35974059, 72868131, 166685338, 166685340, 283219512, 151469197, 7936845,
   ⟨24627, 15625, 223641061313, 223641061314, 50015324305, 50015324306, 454971206406, 454971206423, [(223641061313,223641061314), (11185480209,11185480210), (559445420,559445421), (27980844,27980845), (1399470,1399472), (69994,69996), (3500,3501), (175,176), (8,9), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨975373, 500000, 322205299947, 322205299948, 103816255313, 103816255315, 668211863509, 668211863528, [(322205299947,322205299948), (33450147682,33450147684), (3472669072,3472669073), (360519498,360519500), (37427784,37427785), (3885612,3885613), (403389,403390), (41878,41879), (4347,4348), (451,452), (46,47), (4,5), (0,1), (0,1)]⟩,
   ⟨475373, 250000, 310699460829, 310699460830, 96534154959, 96534154961, 642638841167, 642638841184, [(310699460829,310699460830), (29993109897,29993109899), (2895359518,2895359519), (279501084,279501085), (26981400,26981402), (2604626,2604627), (251435,251436), (24272,24273), (2343,2344), (226,227), (21,22), (2,3), (0,1), (0,1)]⟩,
   ⟨11107, 10000, 52447055479, 52447055480, 2750693628, 2750693629, 104990447188, 104990447203, [(52447055479,52447055480), (144265781,144265782), (396830,396831), (1091,1092), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨223365449, 222140000, 2750693628, 2750693629, 7566315, 7566316, 5501401130, 5501401146, [(2750693628,2750693629), (20812,20813), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg47 : RegCert :=
  ⟨2652, 2847, 25053, 806006, 11146, 2710482, 6, 1, 1, 5318872818, 5318872819, 36604301, 36604302, 74161565, 168940974, 168940976, 286847068, 156526058, 8474588,
   ⟨25053, 15625, 231771473523, 231771473524, 53718015939, 53718015940, 472121385210, 472121385226, [(231771473523,231771473524), (12450303708,12450303710), (668805613,668805614), (35926910,35926911), (1929922,1929923), (103671,103672), (5569,5570), (299,300), (16,17), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨974947, 500000, 322009536613, 322009536614, 103690141669, 103690141671, 667775012116, 667775012132, [(322009536613,322009536614), (33389214470,33389214471), (3462132378,3462132379), (358988996,358988997), (37223619,37223620), (3859722,3859723), (400215,400216), (41498,41499), (4302,4304), (446,447), (46,47), (4,5), (0,1), (0,1)]⟩,
   ⟨474947, 250000, 310294407729, 310294407730, 96282619467, 96282619469, 641742300995, 641742301011, [(310294407729,310294407730), (29875958382,29875958383), (2876535532,2876535533), (276960376,276960377), (26666470,26666471), (2567517,2567518), (247207,247208), (23801,23802), (2291,2292), (220,221), (21,22), (2,3), (0,1), (0,1)]⟩,
   ⟨5573, 5000, 54194646741, 54194646742, 2937059735, 2937059736, 108495596150, 108495596166, [(54194646741,54194646742), (159172914,159172915), (467500,467501), (1373,1374), (4,5), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨56058329, 55730000, 2937059735, 2937059736, 8626319, 8626320, 5874136360, 5874136376, [(2937059735,2937059736), (25336,25337), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg48 : RegCert :=
  ⟨2847, 3138, 25645, 802297, 11205, 2576027, 6, 1, 1, 5285178618, 5285178619, 37480590, 37480591, 75960941, 172057805, 172057807, 291851716, 164142648, 9317590,
   ⟨5129, 3125, 242791373879, 242791373880, 58947651230, 58947651231, 495476425214, 495476425230, [(242791373879,242791373880), (14311981229,14311981230), (843657677,843657678), (49731638,49731639), (2931563,2931564), (172808,172809), (10186,10187), (600,601), (35,36), (2,3), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨194871, 100000, 321737302074, 321737302075, 103514891545, 103514891547, 667167615194, 667167615211, [(321737302074,321737302075), (33304601930,33304601931), (3447522256,3447522257), (356869892,356869893), (36941348,36941349), (3823979,3823980), (395838,395839), (40975,40976), (4241,4242), (439,440), (45,46), (4,5), (0,1), (0,1)]⟩,
   ⟨94871, 50000, 309730725956, 309730725957, 95933122601, 95933122602, 640495068656, 640495068671, [(309730725956,309730725957), (29713435706,29713435707), (2850502670,2850502671), (273457622,273457623), (26233643,26233644), (2516675,2516676), (241432,241433), (23161,23162), (2221,2223), (213,214), (20,21), (1,3), (0,1), (0,1)]⟩,
   ⟨2241, 2000, 56826220231, 56826220232, 3229219305, 3229219306, 113775014257, 113775014272, [(56826220231,56826220232), (183504327,183504328), (592575,592576), (1913,1914), (6,7), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨9022081, 8964000, 3229219305, 3229219306, 10427857, 10427858, 6458461058, 6458461074, [(3229219305,3229219306), (33673,33674), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg49 : RegCert :=
  ⟨3138, 3622, 26530, 796790, 11305, 2377465, 6, 1, 1, 5236231514, 5236231515, 38791575, 38791576, 78655079, 176679656, 176679658, 299256085, 176960992, 10825913,
   ⟨5306, 3125, 258688174593, 258688174594, 66919571674, 66919571675, 529403972521, 529403972537, [(258688174593,258688174594), (17311301840,17311301842), (1158464904,1158464905), (77523975,77523976), (5187871,5187872), (347170,347171), (23232,23233), (1554,1555), (103,105), (6,8), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨97347, 50000, 321329921885, 321329921886, 103252918698, 103252918700, 666258909269, 666258909286, [(321329921885,321329921886), (33178252299,33178252301), (3425751387,3425751388), (353718829,353718830), (36522501,36522502), (3771054,3771055), (389372,389373), (40203,40204), (4151,4152), (428,429), (44,45), (4,5), (0,1), (0,1)]⟩,
   ⟨47347, 25000, 308886339447, 308886339448, 95410770696, 95410770698, 638627634778, 638627634794, [(308886339447,308886339448), (29471083704,29471083705), (2811858809,2811858810), (268281616,268281617), (25596955,25596956), (2442225,2442226), (233014,233015), (22232,22233), (2121,2122), (202,203), (19,20), (1,2), (0,1), (0,1)]⟩,
   ⟨2261, 2000, 61253226942, 61253226943, 3751957810, 3751957811, 122660012734, 122660012749, [(61253226942,61253226943), (229819523,229819524), (862273,862274), (3235,3236), (12,13), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨9112121, 9044000, 3751957810, 3751957811, 14077187, 14077188, 7503950831, 7503950846, [(3751957810,3751957811), (52817,52818), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg50 : RegCert :=
  ⟨3622, 4583, 28000, 787739, 11489, 2083537, 6, 1, 1, 5158429362, 5158429363, 40971781, 40971782, 83141236, 184260593, 184260595, 311357372, 200253231, 13853671,
   ⟨224, 125, 283667621776, 283667621777, 80467319644, 80467319645, 583332314548, 583332314564, [(283667621776,283667621777), (22825973194,22825973195), (1836744881,1836744882), (147797937,147797938), (11892903,11892904), (956990,956991), (77006,77007), (6196,6197), (498,499), (40,41), (3,4), (0,1), (0,1), (0,1)]⟩,
   ⟨243, 125, 320652173913, 320652173914, 102817816635, 102817816636, 664747706034, 664747706050, [(320652173913,320652173914), (32968756421,32968756422), (3389775552,3389775553), (348529321,348529322), (35835023,35835024), (3684478,3684479), (378829,378831), (38950,38951), (4004,4005), (411,412), (42,43), (4,5), (0,1), (0,1)]⟩,
   ⟨236, 125, 307479224376, 307479224377, 94543473422, 94543473424, 635518067716, 635518067732, [(307479224376,307479224377), (29070153877,29070153879), (2748393320,2748393321), (259842650,259842651), (24566426,24566427), (2322595,2322596), (219586,219587), (20760,20761), (1962,1963), (185,186), (17,18), (1,2), (0,1), (0,1)]⟩,
   ⟨11489, 10000, 69291265298, 69291265299, 4801279446, 4801279447, 138804962874, 138804962889, [(69291265298,69291265299), (332686727,332686728), (1597321,1597322), (7669,7670), (36,37), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨231997121, 229780000, 4801279446, 4801279447, 23052284, 23052285, 9602632678, 9602632695, [(4801279446,4801279447), (110680,110681), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg51 : RegCert :=
  ⟨4583, 7438, 30921, 770089, 11943, 1602193, 6, 1, 1, 5015269212, 5015269213, 45313814, 45313815, 92097181, 198989804, 198989806, 334713986, 256165277, 22623877,
   ⟨30921, 15625, 328621148970, 328621148971, 107991859550, 107991859552, 682563369092, 682563369109, [(328621148970,328621148971), (35488408964,35488408966), (3832459276,3832459277), (413874403,413874404), (44695066,44695067), (4826703,4826704), (521244,521245), (56290,56291), (6078,6079), (656,657), (70,71), (7,8), (0,1), (0,1)]⟩,
   ⟨969079, 500000, 319301412653, 319301412654, 101953392122, 101953392123, 661738037484, 661738037502, [(319301412653,319301412654), (32553862129,32553862130), (3318976670,3318976671), (338380929,338380930), (34499083,34499084), (3517298,3517299), (358600,358601), (36560,36561), (3727,3728), (379,381), (38,39), (3,4), (0,1), (0,1)]⟩,
   ⟨469079, 250000, 304666107618, 304666107619, 92821437131, 92821437132, 629310279890, 629310279906, [(304666107618,304666107619), (28279545954,28279545955), (2624948096,2624948097), (243651454,243651455), (22616078,22616079), (2099256,2099257), (194855,194857), (18086,18087), (1678,1679), (155,156), (14,15), (1,2), (0,1), (0,1)]⟩,
   ⟨11943, 10000, 88547600601, 88547600602, 7840677572, 7840677573, 177560239688, 177560239705, [(88547600601,88547600602), (694273186,694273187), (5443572,5443573), (42681,42682), (334,335), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨242635249, 238860000, 7840677572, 7840677573, 61476224, 61476225, 15681676498, 15681676513, [(7840677572,7840677573), (482015,482016), (29,30), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg52 : RegCert :=
  ⟨7438, 18000, 39597, 719962, 13060, 1015023, 5, 1, 1, 4658465058, 4658465059, 58288184, 58288185, 119030861, 240441387, 240441389, 399332813, 385154896, 50812864,
   ⟨39597, 31250, 117817268197, 117817268198, 13880908685, 13880908686, 236733981628, 236733981645, [(117817268197,117817268198), (1635410741,1635410742), (22700987,22700988), (315110,315111), (4374,4375), (60,61), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨960403, 500000, 315257500840, 315257500841, 99387291835, 99387291837, 652744889613, 652744889629, [(315257500840,315257500841), (31332589239,31332589240), (3114061190,3114061191), (309498108,309498109), (30760178,30760179), (3057170,3057171), (303843,303844), (30198,30199), (3001,3002), (298,299), (29,30), (2,3), (0,1), (0,1)]⟩,
   ⟨460403, 250000, 296174143408, 296174143409, 87719123223, 87719123225, 610641275030, 610641275047, [(296174143408,296174143409), (25980136181,25980136182), (2278954767,2278954768), (199907914,199907915), (17535746,17535748), (1538220,1538221), (134931,134932), (11836,11837), (1038,1039), (91,92), (7,9), (0,1), (0,1), (0,1)]⟩,
   ⟨653, 500, 132697311361, 132697311362, 17608576442, 17608576443, 266969030849, 266969030865, [(132697311361,132697311362), (2336610750,2336610751), (41144389,41144390), (724494,724495), (12757,12758), (224,225), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨676409, 653000, 17608576442, 17608576443, 310061964, 310061965, 35220793392, 35220793409, [(17608576442,17608576443), (5459749,5459750), (1692,1693), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Regimes : List RegCert := [r4Reg00, r4Reg01, r4Reg02, r4Reg03, r4Reg04, r4Reg05, r4Reg06, r4Reg07, r4Reg08, r4Reg09, r4Reg10, r4Reg11, r4Reg12, r4Reg13, r4Reg14, r4Reg15, r4Reg16, r4Reg17, r4Reg18, r4Reg19, r4Reg20, r4Reg21, r4Reg22, r4Reg23, r4Reg24, r4Reg25, r4Reg26, r4Reg27, r4Reg28, r4Reg29, r4Reg30, r4Reg31, r4Reg32, r4Reg33, r4Reg34, r4Reg35, r4Reg36, r4Reg37, r4Reg38, r4Reg39, r4Reg40, r4Reg41, r4Reg42, r4Reg43, r4Reg44, r4Reg45, r4Reg46, r4Reg47, r4Reg48, r4Reg49, r4Reg50, r4Reg51, r4Reg52]

theorem r4Regimes_ok : r4Regimes.all checkRegCert = true := by decide +kernel

/-- Verify contiguous tiling of `[0, 18000] / 10^6 = [0, 0.018]`. -/
def checkRegChain (prev : ℕ) : List RegCert → Bool
  | [] => decide (prev = 18000)
  | r :: rs => decide (r.dLoNum = prev) && checkRegChain r.dHiNum rs

theorem r4Regimes_chain : checkRegChain 0 r4Regimes = true := by decide +kernel

theorem r4Regimes_nonempty : r4Regimes ≠ [] := by decide


end SS.Fast.Harmonic

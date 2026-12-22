import Submission.Fast.Harmonic.FourierCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Zero-Gamma Witnessed Integer-Interval Certificate for `LM08-R4A` (`24118 / 50000 = 0.48236`)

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

/-! ## 5. Locked Exact `LM08-R4A` (`24118 / 50000 = 0.48236`) Constants & Certificates -/

def outR3 : ℚ := 24118 / 50000
noncomputable def TR3 : ℝ := 4823597 / 10000000
noncomputable def ηR3 : ℝ := 52323388 / 100000000
noncomputable def αR3 : ℝ := 323 / 1000
noncomputable def γR3 : ℝ := 1677 / 323
noncomputable def vLoR3 : ℝ := 137 / 10000
noncomputable def vHiR3 : ℝ := 165 / 10000
noncomputable def dR3 : ℝ := 365 / 10000
noncomputable def dpR3 : ℝ := 366 / 10000
noncomputable def βR3 : ℝ := 43 / 1000
noncomputable def ℓR3 : ℝ := 2 / 100

noncomputable def μR3 : ℝ := 32879 / 100000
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

/-- Exact witnessed certificate for one discrete `d_M` regime of `LM08-R4A` (`24118 / 50000 = 0.48236`). -/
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
  decide (32879 * (rc.H2hi9 + 2 * rc.ρNum * 1000) ≤ 19000000000000) &&
  decide (100 * (rc.dHiNum * 100000000 + 32879 * (1000000 + rc.lgRmixHi9)) ≤ 29 * 32879 * rc.lgRlo9) &&
  decide (diff9 * 1000000000000 ≤ 2 * (1000000 - 2 * rc.ρNum) * rc.lgRlo9 * rc.gamNum) &&
  decide (10000000000000000 + 32 * 32879 * absDiff9 ≤ 9647190000000000 + 100 * 32879 * (rc.Hlo9 - rc.ρNum * 1000)) &&
  decide (32879 * ((3000000000 - rc.Hlo9 + rc.ρNum * 1000) * 1000000 + 2 * rc.gamNum * rc.lgRmixHi9) +
    2 * (rc.gamNum - 1000000) * rc.dHiNum * 100000000 ≤ 96471900000000000000) &&
  decide (100000000000 + 32879 * rc.ρNum ≤ 48235950000 + 52323388000 + rc.dLoNum * 100000)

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
  hInt : (1 - μR3 * (rc.Hlo - rc.ρ)) / 2 + |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100) * μR3 ≤ 4823595 / 10000000
  hClip : ((3 - rc.Hlo + rc.ρ) / 2 + rc.gam * rc.lgRmixHi) * μR3 + (rc.gam - 1) * rc.dHi ≤ 4823595 / 10000000
  hPair : 1 - rc.dLo + μR3 * rc.ρ - ηR3 ≤ 4823595 / 10000000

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
      have hR : 32879 * ((rc.H2hi9 : ℝ) + 2 * (rc.ρNum : ℝ) * 1000) ≤ 19000000000000 := by exact_mod_cast hBadPN
      unfold μR3 RegCert.H2hi RegCert.ρ; linarith only [hR],
    hDev := by
      have hR : 100 * ((rc.dHiNum : ℝ) * 100000000 + 32879 * (1000000 + (rc.lgRmixHi9 : ℝ))) ≤
          29 * 32879 * (rc.lgRlo9 : ℝ) := by exact_mod_cast hDevN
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
          32 * 32879 * ((if diff9 ≤ rc.B0Num * 1000 then rc.B0Num * 1000 - diff9 else diff9 - rc.B0Num * 1000 : ℕ) : ℝ) ≤
          9647190000000000 + 100 * 32879 * ((rc.Hlo9 - rc.ρNum * 1000 : ℕ) : ℝ) := by exact_mod_cast hIntN
      rw [habs_eq, hdiffR, Nat.cast_sub hρ_le_Hlo] at hR; push_cast at hR
      have habs_sc : |1 - rc.Hlo - rc.ρ - rc.B0| = |1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 - (rc.B0Num : ℝ) * 1000| / 1000000000 := by
        unfold RegCert.Hlo RegCert.ρ RegCert.B0
        rw [show (1 : ℝ) - (rc.Hlo9 : ℝ) / 1000000000 - (rc.ρNum : ℝ) / 1000000 - (rc.B0Num : ℝ) / 1000000 =
          (1000000000 - (rc.Hlo9 : ℝ) - (rc.ρNum : ℝ) * 1000 - (rc.B0Num : ℝ) * 1000) / 1000000000 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      rw [habs_sc]; unfold μR3 RegCert.Hlo RegCert.ρ; linarith only [hR],
    hClip := by
      have hR : 32879 * (((3000000000 - rc.Hlo9 + rc.ρNum * 1000 : ℕ) : ℝ) * 1000000 +
            2 * (rc.gamNum : ℝ) * (rc.lgRmixHi9 : ℝ)) +
          2 * ((rc.gamNum - 1000000 : ℕ) : ℝ) * (rc.dHiNum : ℝ) * 100000000 ≤
          96471900000000000000 := by exact_mod_cast hClipN
      rw [Nat.cast_add, Nat.cast_sub hHlo_le_3B, Nat.cast_sub hgam_loN] at hR; push_cast at hR
      unfold μR3 RegCert.Hlo RegCert.ρ RegCert.gam RegCert.lgRmixHi RegCert.dHi; linarith only [hR],
    hPair := by
      have hR : (100000000000 : ℝ) + 32879 * (rc.ρNum : ℝ) ≤
          48235950000 + 52323388000 + (rc.dLoNum : ℝ) * 100000 := by exact_mod_cast hPairN
      unfold μR3 ηR3 RegCert.dLo RegCert.ρ; linarith only [hR] }

def r4Reg00 : RegCert :=
  ⟨0, 613, 17012, 858670, 10522, 6054538, 6, 1, 1, 5877303429, 5877303430, 24754290, 24754291, 49940750, 124317855, 124317857, 214186938, 73408955, 1866837,
   ⟨17012, 15625, 42497778594, 42497778595, 1806061185, 1806061186, 85046781765, 85046781781, [(42497778594,42497778595), (76753588,76753589), (138621,138622), (250,251), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨245747, 125000, 325685710201, 325685710202, 106071181829, 106071181830, 675988814116, 675988814132, [(325685710201,325685710202), (34545868185,34545868187), (3664321065,3664321066), (388678865,388678867), (41227626,41227627), (4373063,4373064), (463855,463857), (49201,49202), (5218,5219), (553,554), (58,59), (6,7), (0,1), (0,1)]⟩,
   ⟨120747, 62500, 317860592533, 317860592534, 101035356285, 101035356287, 658530890753, 658530890772, [(317860592533,317860592534), (32115158215,32115158217), (3244766452,3244766453), (327836134,327836135), (33123040,33123041), (3346598,3346599), (338124,338125), (34162,34163), (3451,3452), (348,349), (35,36), (3,4), (0,1), (0,1)]⟩,
   ⟨5261, 5000, 25436117337, 25436117338, 646996065, 646996066, 50883210311, 50883210327, [(25436117337,25436117338), (16457067,16457068), (10647,10648), (6,7), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨52678121, 52610000, 646996065, 646996066, 418603, 418604, 1293992310, 1293992325, [(646996065,646996066), (270,271), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg01 : RegCert :=
  ⟨613, 972, 18876, 846042, 10662, 4753746, 6, 1, 1, 5727303113, 5727303114, 27492610, 27492611, 55519328, 135082233, 135082235, 231888510, 92478087, 2961938,
   ⟨18876, 15625, 94229152778, 94229152779, 8879133233, 8879133234, 189019078238, 189019078256, [(94229152778,94229152779), (836673201,836673203), (7428932,7428933), (65962,65963), (585,586), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨245281, 125000, 324837083188, 324837083189, 105519130614, 105519130615, 674090754781, 674090754796, [(324837083188,324837083189), (34276526609,34276526610), (3616829288,3616829289), (381644682,381644683), (40270815,40270816), (4249341,4249342), (448386,448387), (47313,47314), (4992,4993), (526,527), (55,56), (5,6), (0,1), (0,1)]⟩,
   ⟨120281, 62500, 316121478709, 316121478710, 99932789301, 99932789302, 654664115271, 654664115287, [(316121478709,316121478710), (31590901125,31590901126), (3156966865,3156966867), (315484504,315484505), (31527246,31527247), (3150605,3150606), (314848,314849), (31463,31464), (3144,3145), (314,315), (31,32), (3,4), (0,1), (0,1)]⟩,
   ⟨5331, 5000, 32039492788, 32039492789, 1026529098, 1026529099, 64100925403, 64100925419, [(32039492788,32039492789), (32889471,32889472), (33761,33763), (34,35), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨53419561, 53310000, 1026529098, 1026529099, 1053761, 1053762, 2053058916, 2053058932, [(1026529098,1026529099), (1081,1082), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg02 : RegCert :=
  ⟨972, 1231, 19968, 838771, 10748, 4197544, 6, 1, 1, 5646166350, 5646166351, 29099237, 29099239, 58797513, 141260833, 141260836, 241998675, 104068226, 3750210,
   ⟨19968, 15625, 122018374399, 122018374400, 14888483690, 14888483692, 245258796561, 245258796577, [(122018374399,122018374400), (1816668577,1816668578), (27047440,27047441), (402695,402696), (5995,5996), (89,90), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨30626, 15625, 324338933212, 324338933213, 105195743597, 105195743598, 672977125762, 672977125780, [(324338933212,324338933213), (34119075256,34119075258), (3589181492,3589181493), (377566615,377566617), (39718400,39718402), (4178206,4178207), (439529,439530), (46236,46237), (4863,4864), (511,512), (53,54), (5,6), (0,1), (0,1)]⟩,
   ⟨30002, 15625, 315098516229, 315098516230, 99287074929, 99287074931, 652391850478, 652391850495, [(315098516229,315098516230), (31285209990,31285209992), (3106216988,3106216989), (308407198,308407199), (30620848,30620849), (3040254,3040255), (301857,301859), (29970,29971), (2975,2976), (295,296), (29,30), (2,3), (0,1), (0,1)]⟩,
   ⟨2687, 2500, 36051667630, 36051667631, 1299722738, 1299722739, 72134597756, 72134597772, [(36051667630,36051667631), (46857172,46857173), (60901,60902), (79,80), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13469969, 13435000, 1299722738, 1299722739, 1689279, 1689280, 2599446939, 2599446954, [(1299722738,1299722739), (2195,2196), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg03 : RegCert :=
  ⟨1231, 1444, 20756, 833580, 10813, 3856106, 6, 1, 1, 5590327748, 5590327749, 30259711, 30259712, 61167726, 145664483, 145664485, 249182217, 112766845, 4402675,
   ⟨20756, 15625, 141035155713, 141035155714, 19890915146, 19890915148, 283963165879, 283963165896, [(141035155713,141035155714), (2805318314,2805318316), (55800348,55800349), (1109919,1109921), (22077,22078), (439,440), (8,9), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨244811, 125000, 323979005491, 323979005492, 104962395998, 104962396000, 672172746957, 672172746975, [(323979005491,323979005492), (34005612669,34005612671), (3569310583,3569310584), (374643390,374643391), (39323467,39323468), (4127485,4127486), (433230,433231), (45472,45473), (4772,4773), (500,501), (52,53), (5,6), (0,1), (0,1)]⟩,
   ⟨119811, 62500, 314358431471, 314358431472, 98821223436, 98821223438, 650748944416, 650748944433, [(314358431471,314358431472), (31065284795,31065284797), (3069909449,3069909451), (303372207,303372208), (29979612,29979613), (2962621,2962623), (292769,292771), (28931,28932), (2858,2860), (282,283), (27,28), (2,3), (0,1), (0,1)]⟩,
   ⟨10813, 10000, 39062124633, 39062124634, 1525849580, 1525849581, 78164020967, 78164020982, [(39062124633,39062124634), (59602926,59602927), (90945,90946), (138,139), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨216920969, 216260000, 1525849580, 1525849581, 2328216, 2328217, 3051701528, 3051701543, [(1525849580,1525849581), (3552,3553), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg04 : RegCert :=
  ⟨1444, 1637, 21403, 829350, 10868, 3607562, 6, 1, 1, 5546043160, 5546043161, 31213234, 31213235, 63116742, 149247138, 149247140, 255012891, 120086470, 4992095,
   ⟨21403, 15625, 156044074754, 156044074755, 24349753265, 24349753267, 314658903491, 314658903509, [(156044074754,156044074755), (3799634718,3799634720), (92520167,92520168), (2252843,2252844), (54856,54857), (1335,1336), (32,33), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨978597, 500000, 323683194271, 323683194272, 104770810253, 104770810255, 671511814816, 671511814833, [(323683194271,323683194272), (33912550529,33912550530), (3553045396,3553045397), (372255445,372255446), (39001504,39001505), (4086219,4086220), (428116,428117), (44854,44855), (4699,4700), (492,493), (51,52), (5,6), (0,1), (0,1)]⟩,
   ⟨478597, 250000, 313749576240, 313749576241, 98438796590, 98438796592, 649397989302, 649397989321, [(313749576240,313749576241), (30885130715,30885130717), (3040295100,3040295101), (299282990,299282992), (29461057,29461058), (2900110,2900112), (285483,285484), (28102,28103), (2766,2767), (272,273), (26,27), (2,3), (0,1), (0,1)]⟩,
   ⟨2717, 2500, 41594786275, 41594786276, 1730126245, 1730126246, 83237598567, 83237598583, [(41594786275,41594786276), (71964231,71964232), (124507,124508), (215,216), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13632089, 13585000, 1730126245, 1730126246, 2993336, 2993337, 3460255942, 3460255957, [(1730126245,1730126246), (5178,5179), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg05 : RegCert :=
  ⟨1637, 1827, 21990, 825537, 10919, 3403934, 6, 1, 1, 5507008585, 5507008586, 32078878, 32078879, 64887296, 152472582, 152472584, 260251791, 126840735, 5568706,
   ⟨4398, 3125, 169214409145, 169214409146, 28633516262, 28633516263, 341715608940, 341715608957, [(169214409145,169214409146), (4845203536,4845203537), (138735214,138735215), (3972477,3972478), (113745,113747), (3256,3257), (93,94), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨97801, 50000, 323414591240, 323414591241, 104596997826, 104596997828, 670911796499, 670911796518, [(323414591240,323414591241), (33828195296,33828195298), (3538327669,3538327671), (370098451,370098452), (38711186,38711187), (4049073,4049074), (423520,423521), (44298,44300), (4633,4634), (484,485), (50,51), (5,6), (0,1), (0,1)]⟩,
   ⟨47801, 25000, 313196247304, 313196247305, 98091889325, 98091889326, 648170734906, 648170734922, [(313196247304,313196247305), (30722011627,30722011628), (3013580164,3013580165), (295607771,295607773), (28996724,28996725), (2844343,2844344), (279006,279008), (27368,27369), (2684,2685), (263,264), (25,26), (2,3), (0,1), (0,1)]⟩,
   ⟨10919, 10000, 43931354271, 43931354272, 1929963888, 1929963889, 87919298036, 87919298051, [(43931354271,43931354272), (84785927,84785928), (163633,163634), (315,316), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨219224561, 218380000, 1929963888, 1929963889, 3724760, 3724761, 3859932568, 3859932583, [(1929963888,1929963889), (7188,7189), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg06 : RegCert :=
  ⟨1827, 2029, 22568, 821806, 10971, 3218716, 6, 1, 1, 5469577618, 5469577619, 32931757, 32931758, 66632829, 155625980, 155625982, 265364146, 133695032, 6185936,
   ⟨22568, 15625, 181787238499, 181787238500, 33046600081, 33046600082, 367660778072, 367660778089, [(181787238499,181787238500), (6007450170,6007450171), (198525803,198525804), (6560602,6560603), (216805,216806), (7164,7165), (236,237), (7,8), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨122179, 62500, 323149897931, 323149897932, 104425856532, 104425856534, 670320625794, 670320625810, [(323149897931,323149897932), (33745204879,33745204881), (3523871923,3523871924), (367983343,367983344), (38426975,38426976), (4012769,4012770), (419036,419037), (43758,43759), (4569,4570), (477,478), (49,50), (5,6), (0,1), (0,1)]⟩,
   ⟨59679, 31250, 312650529534, 312650529535, 97750353617, 97750353619, 646960823533, 646960823549, [(312650529534,312650529535), (30561699820,30561699822), (2987416964,2987416965), (292021064,292021065), (28545162,28545163), (2790299,2790300), (272752,272753), (26661,26662), (2606,2607), (254,255), (24,25), (2,3), (0,1), (0,1)]⟩,
   ⟨10971, 10000, 46302036145, 46302036146, 2143878551, 2143878552, 92670334839, 92670334855, [(46302036145,46302036146), (99265942,99265943), (212814,212815), (456,457), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨220362841, 219420000, 2143878551, 2143878552, 4596215, 4596216, 4287763670, 4287763686, [(2143878551,2143878552), (9853,9854), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg07 : RegCert :=
  ⟨2029, 2261, 23183, 817860, 11028, 3037534, 6, 1, 1, 5430788919, 5430788920, 33839786, 33839787, 68492422, 158957257, 158957259, 270754662, 141171172, 6895975,
   ⟨23183, 15625, 194753659039, 194753659040, 37928987709, 37928987710, 394547055825, 394547055842, [(194753659039,194753659040), (7386809139,7386809141), (280174193,280174194), (10626723,10626724), (403060,403061), (15287,15288), (579,580), (21,22), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨976817, 500000, 322868033073, 322868033074, 104243766780, 104243766782, 669691227982, 669691227999, [(322868033073,322868033074), (33656979940,33656979942), (3508530367,3508530368), (365742421,365742422), (38126367,38126368), (3974436,3974437), (414310,414311), (43189,43190), (4502,4503), (469,470), (48,49), (5,6), (0,1), (0,1)]⟩,
   ⟨476817, 250000, 312068925190, 312068925191, 97387014069, 97387014070, 645671851607, 645671851627, [(312068925190,312068925191), (30391460807,30391460809), (2959733621,2959733622), (288239619,288239620), (28070795,28070796), (2733730,2733732), (266229,266230), (25927,25928), (2524,2526), (245,246), (23,24), (2,3), (0,1), (0,1)]⟩,
   ⟨2757, 2500, 48887198021, 48887198022, 2389958130, 2389958131, 97852400164, 97852400179, [(48887198021,48887198022), (116838356,116838357), (279238,279239), (667,668), (1,2), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨13851049, 13785000, 2389958130, 2389958131, 5711899, 5711900, 4779925360, 4779925376, [(2389958130,2389958131), (13651,13652), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg08 : RegCert :=
  ⟨2261, 2552, 23888, 813366, 11096, 2846496, 6, 1, 1, 5387570119, 5387570120, 34881401, 34881402, 70627104, 162746429, 162746431, 276873374, 150039692, 7788010,
   ⟨23888, 15625, 209121048768, 209121048769, 43731613037, 43731613039, 424504045168, 424504045185, [(209121048768,209121048769), (9145200782,9145200784), (399934381,399934382), (17489775,17489776), (764856,764857), (33448,33449), (1462,1463), (63,64), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨61007, 31250, 322544630759, 322544630760, 104035038831, 104035038833, 668969235497, 668969235515, [(322544630759,322544630760), (33555943185,33555943187), (3490993852,3490993853), (363185680,363185682), (37784036,37784037), (3930863,3930864), (408947,408948), (42544,42545), (4426,4427), (460,461), (47,48), (4,5), (0,1), (0,1)]⟩,
   ⟨29757, 15625, 311400995989, 311400995990, 96970580302, 96970580304, 644192202802, 644192202820, [(311400995989,311400995990), (30196735287,30196735289), (2928194944,2928194945), (283948762,283948764), (27534676,27534677), (2670053,2670054), (258916,258917), (25107,25108), (2434,2435), (236,237), (22,23), (2,3), (0,1), (0,1)]⟩,
   ⟨1387, 1250, 51952976867, 51952976868, 2699111805, 2699111806, 103999590015, 103999590030, [(51952976867,51952976868), (140226893,140226894), (378488,378489), (1021,1022), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨3486269, 3467500, 2699111805, 2699111806, 7285204, 7285205, 5398236718, 5398236734, [(2699111805,2699111806), (19663,19664), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg09 : RegCert :=
  ⟨2552, 2959, 24773, 807767, 11186, 2628033, 6, 1, 1, 5335087600, 5335087601, 36190026, 36190027, 73311290, 167459615, 167459617, 284465260, 161694235, 9042269,
   ⟨24773, 15625, 226446853804, 226446853805, 51278177597, 51278177599, 460882154790, 460882154808, [(226446853804,226446853805), (11611781985,11611781987), (595431018,595431019), (30532617,30532618), (1565656,1565658), (80283,80285), (4116,4117), (211,212), (10,11), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨975227, 500000, 322138220084, 322138220085, 103773032838, 103773032840, 668062165985, 668062166000, [(322138220084,322138220085), (33429260091,33429260092), (3469055705,3469055706), (359994431,359994432), (37357713,37357715), (3876723,3876724), (402299,402300), (41747,41748), (4332,4333), (449,450), (46,47), (4,5), (0,1), (0,1)]⟩,
   ⟨475227, 250000, 310560693410, 310560693411, 96447944291, 96447944292, 642331666746, 642331666764, [(310560693410,310560693411), (29952940456,29952940458), (2888899532,2888899533), (278628421,278628422), (26873138,26873139), (2591858,2591860), (249979,249980), (24109,24111), (2325,2326), (224,225), (21,22), (2,3), (0,1), (0,1)]⟩,
   ⟨5593, 5000, 55980364391, 55980364392, 3133801197, 3133801198, 112077903402, 112077903417, [(55980364391,55980364392), (175431332,175431333), (549766,549767), (1722,1723), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨56281649, 55930000, 3133801197, 3133801198, 9820709, 9820710, 6267622911, 6267622926, [(3133801197,3133801198), (30776,30777), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg10 : RegCert :=
  ⟨2959, 3620, 26011, 800014, 11321, 2357291, 6, 1, 1, 5264734324, 5264734325, 38022615, 38022616, 77074517, 173974613, 173974615, 294924956, 179001399, 11076363,
   ⟨26011, 15625, 249447593428, 249447593429, 62224101867, 62224101868, 509647329843, 509647329859, [(249447593428,249447593429), (15521652463,15521652465), (965820884,965820885), (60097337,60097338), (3739502,3739503), (232687,232688), (14478,14479), (900,901), (56,57), (3,4), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨973989, 500000, 321568885520, 321568885521, 103406548134, 103406548136, 666791911514, 666791911530, [(321568885520,321568885521), (33252328438,33252328440), (3438508501,3438508502), (355564294,355564295), (36767676,36767677), (3802018,3802019), (393153,393154), (40654,40655), (4203,4204), (434,435), (44,45), (4,5), (0,1), (0,1)]⟩,
   ⟨473989, 250000, 309381772374, 309381772375, 95717081077, 95717081078, 639723196804, 639723196820, [(309381772374,309381772375), (29613120190,29613120191), (2834481426,2834481427), (271308288,271308289), (25968837,25968838), (2485661,2485662), (237920,237921), (22773,22774), (2179,2180), (208,209), (19,21), (1,3), (0,1), (0,1)]⟩,
   ⟨11321, 10000, 61957694292, 61957694293, 3838755881, 3838755883, 124074315099, 124074315116, [(61957694292,61957694293), (237840463,237840464), (913011,913012), (3504,3505), (13,14), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨228165041, 226420000, 3838755881, 3838755882, 14736046, 14736047, 7677549474, 7677549489, [(3838755881,3838755882), (56568,56569), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg11 : RegCert :=
  ⟨3620, 4997, 28022, 787605, 11571, 1981740, 6, 1, 1, 5157296261, 5157296262, 41004434, 41004436, 83208482, 184373163, 184373166, 311536658, 210513551, 15304545,
   ⟨28022, 15625, 284028684674, 284028684675, 80672293717, 80672293719, 584117720319, 584117720335, [(284028684674,284028684675), (22913245474,22913245475), (1848464068,1848464070), (149119836,149119837), (12029839,12029840), (970474,970475), (78290,78291), (6315,6316), (509,510), (41,42), (3,4), (0,1), (0,1), (0,1)]⟩,
   ⟨485989, 250000, 320642020464, 320642020465, 102811305287, 102811305288, 664725072029, 664725072046, [(320642020464,320642020465), (32965624653,32965624655), (3389238900,3389238901), (348452075,348452076), (35824812,35824813), (3683195,3683196), (378674,378675), (38931,38933), (4002,4003), (411,412), (42,43), (4,5), (0,1), (0,1)]⟩,
   ⟨235989, 125000, 307458121992, 307458121993, 94530496778, 94530496780, 635471456460, 635471456478, [(307458121992,307458121993), (29064169010,29064169012), (2747450334,2747450336), (259717844,259717846), (24551256,24551258), (2320842,2320843), (219390,219391), (20739,20740), (1960,1961), (185,186), (17,18), (1,2), (0,1), (0,1)]⟩,
   ⟨11571, 10000, 72829261508, 72829261509, 5304101331, 5304101332, 145916874896, 145916874912, [(72829261508,72829261509), (386293782,386293783), (2048941,2048942), (10867,10868), (57,58), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨233888041, 231420000, 5304101331, 5304101332, 28133490, 28133491, 10608302144, 10608302159, [(5304101331,5304101332), (149222,149223), (4,5), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg12 : RegCert :=
  ⟨4997, 10670, 32210, 762433, 12392, 1316916, 5, 1, 1, 4956347529, 4956347530, 47234062, 47234063, 96067074, 205356606, 205356608, 344746341, 309409049, 32927592,
   ⟨3221, 3125, 15127639457, 15127639458, 228845475, 228845476, 30257587157, 30257587173, [(15127639457,15127639458), (3461891,3461892), (792,793), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨96779, 50000, 318703629265, 318703629266, 101572003306, 101572003308, 660407023162, 660407023179, [(318703629265,318703629266), (32371366085,32371366087), (3288024503,3288024504), (333971235,333971236), (33922127,33922128), (3445538,3445539), (349970,349971), (35547,35548), (3610,3611), (366,367), (37,38), (3,4), (0,1), (0,1)]⟩,
   ⟨46779, 25000, 303417434068, 303417434069, 92062139296, 92062139298, 626558559397, 626558559412, [(303417434068,303417434069), (27933258080,27933258081), (2571595496,2571595497), (236746582,236746583), (21795396,21795397), (2006530,2006531), (184725,184726), (17006,17007), (1565,1566), (144,145), (13,14), (1,2), (0,1), (0,1)]⟩,
   ⟨1549, 1250, 106823865666, 106823865667, 11411338275, 11411338277, 214466010117, 214466010133, [(106823865666,106823865667), (1219003266,1219003268), (13910458,13910459), (158736,158737), (1811,1812), (20,21), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨3961901, 3872500, 11411338275, 11411338276, 130218641, 130218642, 22823667272, 22823667287, [(11411338275,11411338276), (1485968,1485969), (193,194), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Reg13 : RegCert :=
  ⟨10670, 18000, 45000, 690235, 13006, 1000192, 5, 1, 1, 4473931188, 4473931189, 66427361, 66427362, 136061550, 264765033, 264765035, 436469818, 379177328, 49265451,
   ⟨36, 25, 180327868852, 180327868853, 32518140284, 32518140286, 364643113583, 364643113598, [(180327868852,180327868853), (5863926936,5863926937), (190683998,190683999), (6200688,6200690), (201634,201635), (6556,6557), (213,214), (6,7), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨191, 100, 312714776632, 312714776633, 97790531524, 97790531525, 647103242052, 647103242067, [(312714776632,312714776633), (30580544222,30580544223), (2990487673,2990487674), (292441379,292441380), (28597997,28597998), (2796613,2796614), (273482,273483), (26743,26745), (2615,2616), (255,256), (24,26), (2,3), (0,1), (0,1)]⟩,
   ⟨91, 50, 290780141843, 290780141844, 84553090890, 84553090891, 598836501081, 598836501096, [(290780141843,290780141844), (24586359762,24586359763), (2078852711,2078852712), (175773422,175773423), (14862186,14862187), (1256643,1256644), (106253,106254), (8984,8985), (759,760), (64,65), (5,6), (0,1), (0,1), (0,1)]⟩,
   ⟨6503, 5000, 130661566547, 130661566548, 17072444972, 17072444973, 262825696447, 262825696463, [(130661566547,130661566548), (2230712404,2230712405), (38083714,38083715), (650182,650183), (11100,11101), (189,190), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩,
   ⟨67289009, 65030000, 17072444972, 17072444973, 291468377, 291468378, 34148207908, 34148207924, [(17072444972,17072444973), (4976077,4976078), (1450,1451), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩⟩

def r4Regimes : List RegCert := [r4Reg00, r4Reg01, r4Reg02, r4Reg03, r4Reg04, r4Reg05, r4Reg06, r4Reg07, r4Reg08, r4Reg09, r4Reg10, r4Reg11, r4Reg12, r4Reg13]

theorem r4Regimes_ok : r4Regimes.all checkRegCert = true := by decide +kernel

/-- Verify contiguous tiling of `[0, 18000] / 10^6 = [0, 0.018]`. -/
def checkRegChain (prev : ℕ) : List RegCert → Bool
  | [] => decide (prev = 18000)
  | r :: rs => decide (r.dLoNum = prev) && checkRegChain r.dHiNum rs

theorem r4Regimes_chain : checkRegChain 0 r4Regimes = true := by decide +kernel

theorem r4Regimes_nonempty : r4Regimes ≠ [] := by decide


end SS.Fast.Harmonic

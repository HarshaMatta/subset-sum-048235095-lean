import Submission.Fast.Liu5.Params
import Submission.Fast.Liu5.Cost
import Submission.Fast.Liu5.Coverage
import Submission.Fast.Harmonic.Cert
import Submission.Fast.Numbers.Asym

/-!
# Quantitative Rate Certificate for `LM08-R4A` (`24118 / 50000 = 0.48236`)

Generic multi-regime proof parameterized over ANY `rc : RegCert` satisfying `checkRegCert rc = true`
(verified across all 14 contiguous `d_M` regimes covering `[0, 0.018]` by `Harmonic.r4Regimes_ok`):
1. Elementary binomial upper/lower bounds at `rc.ρ` and `2 * rc.ρ`.
2. Our elementary `r`-power layer bound `choose_mul_r_pow_gamma_le` combining `choose_mul_r_pow_abs_le`
   with `regThresh n rc.dHiNum ≤ (m + 1) * C(m, k)` for any `γ ≥ 1` (zero Stirling, zero `h(θ)` calculus!).
3. Active-layer geometry (`m₁`, `j₁`, `j₂` feasibility, `k = j₁ + (m₂ - j₂)`, `1 ≤ K ≤ 2^{L0R3 n}`).
4. Expected retained list bounds on both sides (`≤ 2^{30} (n+1)^9 2^{0.4823595 n}`) uniformly across all 14 regimes.
5. `Small` decay of all four Liu §5 error components at `capR3 n = 2^(4823597 * n / 10000000 + 1)`
   and `BmaxR3 n = 32 * n * 2^((1 / 2^23) * n)`.
-/

open Finset Real Filter SS.Fast.Harmonic SS.Fast.Numbers

namespace SS.Fast.Liu5

theorem two_rpow_mul_nat (x : ℝ) (k : ℕ) : (2 : ℝ) ^ (x * (k : ℝ)) = ((2 : ℝ) ^ x) ^ k := by
  rw [rpow_mul (by norm_num), rpow_natCast]

/-! ## Elementary binomial upper and lower bounds at `rc.ρ` and `2 * rc.ρ` -/

theorem choose_le_rho_rpow (rc : RegCert) (hrc : checkRegCert rc = true) (N j : ℕ) (hj : j ≤ N) :
    (N.choose j : ℝ) ≤ (2 : ℝ) ^ (rc.Hhi * (N : ℝ) + 6 * |(j : ℝ) - rc.ρ * (N : ℝ)|) := by
  have hs := checkRegCert_sound rc hrc
  have hp0 : (0 : ℝ) < rc.ρ := by
    unfold RegCert.ρ; have := hs.hρ_lo; positivity
  have hq0 : (0 : ℝ) < 1 - rc.ρ := by
    unfold RegCert.ρ; have : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
    linarith
  have hterm : (N.choose j : ℝ) * rc.ρ ^ j * (1 - rc.ρ) ^ (N - j) ≤ 1 := by
    have hsum := add_pow rc.ρ (1 - rc.ρ) N
    rw [show rc.ρ + (1 - rc.ρ) = 1 by ring, one_pow] at hsum
    have hle := single_le_sum (s := range (N + 1))
      (f := fun k => rc.ρ ^ k * (1 - rc.ρ) ^ (N - k) * (N.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (by omega : j < N + 1))
    linarith [show (N.choose j : ℝ) * rc.ρ ^ j * (1 - rc.ρ) ^ (N - j) =
      rc.ρ ^ j * (1 - rc.ρ) ^ (N - j) * (N.choose j : ℝ) by ring]
  have hp_pow : (2 : ℝ) ^ (-rc.lpHi * (j : ℝ)) ≤ rc.ρ ^ j := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) hs.hρ_ge j
  have hq_pow : (2 : ℝ) ^ (-rc.lqHi * ((N - j : ℕ) : ℝ)) ≤ (1 - rc.ρ) ^ (N - j) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) hs.h1ρ_ge (N - j)
  have hprod : (N.choose j : ℝ) *
      (2 : ℝ) ^ (-rc.lpHi * (j : ℝ) + -rc.lqHi * ((N - j : ℕ) : ℝ)) ≤ 1 := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (N.choose j))
    linarith [show (N.choose j : ℝ) * rc.ρ ^ j * (1 - rc.ρ) ^ (N - j) =
      (N.choose j : ℝ) * (rc.ρ ^ j * (1 - rc.ρ) ^ (N - j)) by ring]
  have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hj
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-rc.lpHi * (j : ℝ) + -rc.lqHi * ((N - j : ℕ) : ℝ)) := by positivity
  have hdiv : (N.choose j : ℝ) ≤ (2 : ℝ) ^ (-(-rc.lpHi * (j : ℝ) + -rc.lqHi * ((N - j : ℕ) : ℝ))) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (le_div_iff₀ hpos).mpr hprod
  refine hdiv.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hNj]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlp0 : (0 : ℝ) ≤ rc.lpHi := by unfold RegCert.lpHi; positivity
  have hlq0 : (0 : ℝ) ≤ rc.lqHi := by unfold RegCert.lqHi; positivity
  have hdiff_abs : |rc.lpHi - rc.lqHi| ≤ 6 := by
    rw [abs_le]; constructor <;> linarith [hs.hlpHi_hi, hs.hlqHi_hi]
  have hlin : (rc.lpHi - rc.lqHi) * ((j : ℝ) - rc.ρ * (N : ℝ)) ≤ 6 * |(j : ℝ) - rc.ρ * (N : ℝ)| := by
    calc (rc.lpHi - rc.lqHi) * ((j : ℝ) - rc.ρ * (N : ℝ))
        ≤ |(rc.lpHi - rc.lqHi) * ((j : ℝ) - rc.ρ * (N : ℝ))| := le_abs_self _
      _ = |rc.lpHi - rc.lqHi| * |(j : ℝ) - rc.ρ * (N : ℝ)| := abs_mul _ _
      _ ≤ 6 * |(j : ℝ) - rc.ρ * (N : ℝ)| := mul_le_mul_of_nonneg_right hdiff_abs (abs_nonneg _)
  have hid : -(-rc.lpHi * (j : ℝ) + -rc.lqHi * ((N : ℝ) - (j : ℝ))) =
      (rc.ρ * rc.lpHi + (1 - rc.ρ) * rc.lqHi) * (N : ℝ) + (rc.lpHi - rc.lqHi) * ((j : ℝ) - rc.ρ * (N : ℝ)) := by ring
  rw [hid]
  nlinarith [hs.hHhi_ge, hlin, hN0]

theorem choose_le_two_rho_rpow (rc : RegCert) (hrc : checkRegCert rc = true) (m s : ℕ) (hs_le : s ≤ m) :
    (m.choose s : ℝ) ≤ (2 : ℝ) ^ (rc.H2hi * (m : ℝ) + 5 * |(s : ℝ) - 2 * rc.ρ * (m : ℝ)|) := by
  have hs := checkRegCert_sound rc hrc
  have hp0 : (0 : ℝ) < 2 * rc.ρ := by unfold RegCert.ρ; have := hs.hρ_lo; positivity
  have hq0 : (0 : ℝ) < 1 - 2 * rc.ρ := by
    unfold RegCert.ρ; have : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
    linarith
  have hterm : (m.choose s : ℝ) * (2 * rc.ρ) ^ s * (1 - 2 * rc.ρ) ^ (m - s) ≤ 1 := by
    have hsum := add_pow (2 * rc.ρ) (1 - 2 * rc.ρ) m
    rw [show 2 * rc.ρ + (1 - 2 * rc.ρ) = 1 by ring, one_pow] at hsum
    have hle := single_le_sum (s := range (m + 1))
      (f := fun k => (2 * rc.ρ) ^ k * (1 - 2 * rc.ρ) ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (by omega : s < m + 1))
    linarith [show (m.choose s : ℝ) * (2 * rc.ρ) ^ s * (1 - 2 * rc.ρ) ^ (m - s) =
      (2 * rc.ρ) ^ s * (1 - 2 * rc.ρ) ^ (m - s) * (m.choose s : ℝ) by ring]
  have hp_pow : (2 : ℝ) ^ (-(rc.lpHi - 1) * (s : ℝ)) ≤ (2 * rc.ρ) ^ s := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) hs.h2ρ_ge s
  have hq_pow : (2 : ℝ) ^ (-rc.l2qHi * ((m - s : ℕ) : ℝ)) ≤ (1 - 2 * rc.ρ) ^ (m - s) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) hs.h12ρ_ge (m - s)
  have hprod : (m.choose s : ℝ) *
      (2 : ℝ) ^ (-(rc.lpHi - 1) * (s : ℝ) + -rc.l2qHi * ((m - s : ℕ) : ℝ)) ≤ 1 := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m.choose s))
    linarith [show (m.choose s : ℝ) * (2 * rc.ρ) ^ s * (1 - 2 * rc.ρ) ^ (m - s) =
      (m.choose s : ℝ) * ((2 * rc.ρ) ^ s * (1 - 2 * rc.ρ) ^ (m - s)) by ring]
  have hms : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(rc.lpHi - 1) * (s : ℝ) + -rc.l2qHi * ((m - s : ℕ) : ℝ)) := by positivity
  have hdiv : (m.choose s : ℝ) ≤ (2 : ℝ) ^ (-(-(rc.lpHi - 1) * (s : ℝ) + -rc.l2qHi * ((m - s : ℕ) : ℝ))) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (le_div_iff₀ hpos).mpr hprod
  refine hdiv.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hms]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl2q0 : (0 : ℝ) ≤ rc.l2qHi := by unfold RegCert.l2qHi; positivity
  have hdiff_abs : |(rc.lpHi - 1) - rc.l2qHi| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith [hs.hlpHi_lo, hs.hlpHi_hi, hs.hl2qHi_hi]
  have hlin : ((rc.lpHi - 1) - rc.l2qHi) * ((s : ℝ) - 2 * rc.ρ * (m : ℝ)) ≤
      5 * |(s : ℝ) - 2 * rc.ρ * (m : ℝ)| := by
    calc ((rc.lpHi - 1) - rc.l2qHi) * ((s : ℝ) - 2 * rc.ρ * (m : ℝ))
        ≤ |((rc.lpHi - 1) - rc.l2qHi) * ((s : ℝ) - 2 * rc.ρ * (m : ℝ))| := le_abs_self _
      _ = |(rc.lpHi - 1) - rc.l2qHi| * |(s : ℝ) - 2 * rc.ρ * (m : ℝ)| := abs_mul _ _
      _ ≤ 5 * |(s : ℝ) - 2 * rc.ρ * (m : ℝ)| := mul_le_mul_of_nonneg_right hdiff_abs (abs_nonneg _)
  have hid : -(-(rc.lpHi - 1) * (s : ℝ) + -rc.l2qHi * ((m : ℝ) - (s : ℝ))) =
      (2 * rc.ρ * (rc.lpHi - 1) + (1 - 2 * rc.ρ) * rc.l2qHi) * (m : ℝ) +
      ((rc.lpHi - 1) - rc.l2qHi) * ((s : ℝ) - 2 * rc.ρ * (m : ℝ)) := by ring
  rw [hid]
  nlinarith [hs.hH2hi_ge, hlin, hm0]

theorem choose_modal_ge_rpow (rc : RegCert) (hrc : checkRegCert rc = true) (N : ℕ) (hN : 1 ≤ N) :
    let jStar := (N + 1) * rc.ρNum / 1000000
    (2 : ℝ) ^ (rc.Hlo * (N : ℝ) - 7) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := by
  intro jStar
  have hs := checkRegCert_sound rc hrc
  have hρ_lo := hs.hρ_lo
  have hρ_hi := hs.hρ_hi
  have hp0 : (0 : ℝ) < rc.ρ := by unfold RegCert.ρ; positivity
  have hp1 : rc.ρ < 1 := by
    unfold RegCert.ρ
    have hρ : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hρ_hi
    linarith only [hρ]
  have hjN : jStar ≤ N := by
    have h1 := Nat.mul_div_le ((N + 1) * rc.ρNum) 1000000
    change 1000000 * jStar ≤ (N + 1) * rc.ρNum at h1
    have h2 : (N + 1) * rc.ρNum ≤ (N + 1) * 45000 := Nat.mul_le_mul_left _ hρ_hi
    omega
  have hlo : (jStar : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * rc.ρ := by
    unfold RegCert.ρ; dsimp only [jStar]
    rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self ((N + 1) * rc.ρNum) 1000000
  have hhi : ((N + 1 : ℕ) : ℝ) * rc.ρ ≤ ((jStar + 1 : ℕ) : ℝ) := by
    unfold RegCert.ρ; dsimp only [jStar]
    rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
    have hlt := Nat.lt_div_mul_add (a := (N + 1) * rc.ρNum) (show 0 < 1000000 by norm_num)
    have hR : (((N + 1) * rc.ρNum : ℕ) : ℝ) < (((N + 1) * rc.ρNum / 1000000 : ℕ) : ℝ) * 1000000 + 1000000 := by
      exact_mod_cast hlt
    push_cast at hR ⊢; linarith
  have hmax := binom_max_term_ge N jStar hjN hp0 hp1 hlo hhi
  have hp_pow : rc.ρ ^ jStar ≤ (2 : ℝ) ^ (-rc.lpLo * (jStar : ℝ)) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ hp0.le hs.hρ_le jStar
  have hq_pow : (1 - rc.ρ) ^ (N - jStar) ≤ (2 : ℝ) ^ (-rc.lqLo * ((N - jStar : ℕ) : ℝ)) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by linarith) hs.h1ρ_le (N - jStar)
  have hprod : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) *
      (2 : ℝ) ^ (-rc.lpLo * (jStar : ℝ) + -rc.lqLo * ((N - jStar : ℕ) : ℝ)) := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg (N + 1)) (Nat.cast_nonneg (N.choose jStar)))
    linarith [show ((N + 1 : ℕ) : ℝ) * ((N.choose jStar : ℝ) * rc.ρ ^ jStar * (1 - rc.ρ) ^ (N - jStar)) =
      ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) * (rc.ρ ^ jStar * (1 - rc.ρ) ^ (N - jStar)) by ring]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-rc.lpLo * (jStar : ℝ) + -rc.lqLo * ((N - jStar : ℕ) : ℝ)) := by positivity
  have hge : (2 : ℝ) ^ (-(-rc.lpLo * (jStar : ℝ) + -rc.lqLo * ((N - jStar : ℕ) : ℝ))) ≤
      ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  refine (rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hge
  have hNj : ((N - jStar : ℕ) : ℝ) = (N : ℝ) - (jStar : ℝ) := Nat.cast_sub hjN
  rw [hNj]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlp_le6 : rc.lpLo ≤ 6 := hs.hlpLo_le.trans hs.hlpHi_hi
  have hlq_le1 : rc.lqLo ≤ 1 := hs.hlqLo_le.trans hs.hlqHi_hi
  have hlp0 : (0 : ℝ) ≤ rc.lpLo := by unfold RegCert.lpLo; positivity
  have hlq0 : (0 : ℝ) ≤ rc.lqLo := by unfold RegCert.lqLo; positivity
  push_cast at hlo hhi
  have hj_diff_lo : -1 ≤ (jStar : ℝ) - rc.ρ * (N : ℝ) := by nlinarith
  have hj_diff_hi : (jStar : ℝ) - rc.ρ * (N : ℝ) ≤ 1 := by nlinarith
  have hid : -(-rc.lpLo * (jStar : ℝ) + -rc.lqLo * ((N : ℝ) - (jStar : ℝ))) =
      (rc.ρ * rc.lpLo + (1 - rc.ρ) * rc.lqLo) * (N : ℝ) + (rc.lpLo - rc.lqLo) * ((jStar : ℝ) - rc.ρ * (N : ℝ)) := by ring
  rw [hid]
  have hbd : -(7 : ℝ) ≤ (rc.lpLo - rc.lqLo) * ((jStar : ℝ) - rc.ρ * (N : ℝ)) := by
    nlinarith [hlp_le6, hlq_le1, hlp0, hlq0, hj_diff_lo, hj_diff_hi]
  nlinarith [hs.hHlo_le, hN0, hbd]

theorem choose_near_modal_ge_rpow (rc : RegCert) (hrc : checkRegCert rc = true)
    (N j : ℕ) (hN : 10 ≤ N) (hjN : j ≤ N)
    (hnear : Int.natAbs ((j : ℤ) - (((N + 1) * rc.ρNum / 1000000 : ℕ) : ℤ)) ≤ 2) :
    (2 : ℝ) ^ (rc.Hlo * (N : ℝ) - 7) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 * (N.choose j : ℝ) := by
  have hs := checkRegCert_sound rc hrc
  set jStar := (N + 1) * rc.ρNum / 1000000
  have hbase := choose_modal_ge_rpow rc hrc N (by omega)
  have hshift : N.choose jStar ≤ (N + 1) ^ 2 * N.choose j := by
    have hjS : jStar ≤ N := by
      have h1 := Nat.mul_div_le ((N + 1) * rc.ρNum) 1000000
      change 1000000 * jStar ≤ (N + 1) * rc.ρNum at h1
      have h2 : (N + 1) * rc.ρNum ≤ (N + 1) * 45000 := Nat.mul_le_mul_left _ hs.hρ_hi
      clear * - hN h1 h2; omega
    have hcase : jStar = j ∨ jStar = j + 1 ∨ jStar = j + 2 ∨ j = jStar + 1 ∨ j = jStar + 2 := by
      clear * - hnear; omega
    rcases hcase with h | h | h | h | h
    · rw [h]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · have h1 := (choose_le_mul_succ N j (by omega)).2
      rw [h]
      calc N.choose (j + 1) ≤ (N + 1) * N.choose j := h1
        _ ≤ (N + 1) ^ 2 * N.choose j := Nat.mul_le_mul_right _ (by nlinarith)
    · have h1 := (choose_le_mul_succ N (j + 1) (by omega)).2
      have h2 := (choose_le_mul_succ N j (by omega)).2
      rw [h]
      calc N.choose (j + 2) ≤ (N + 1) * N.choose (j + 1) := h1
        _ ≤ (N + 1) * ((N + 1) * N.choose j) := Nat.mul_le_mul_left _ h2
        _ = (N + 1) ^ 2 * N.choose j := by ring
    · have h1 := (choose_le_mul_succ N jStar (by omega)).1
      rw [h]
      calc N.choose jStar ≤ (N + 1) * N.choose (jStar + 1) := h1
        _ ≤ (N + 1) ^ 2 * N.choose (jStar + 1) := Nat.mul_le_mul_right _ (by nlinarith)
    · have h1 := (choose_le_mul_succ N jStar (by omega)).1
      have h2 := (choose_le_mul_succ N (jStar + 1) (by omega)).1
      rw [h]
      calc N.choose jStar ≤ (N + 1) * N.choose (jStar + 1) := h1
        _ ≤ (N + 1) * ((N + 1) * N.choose (jStar + 2)) := Nat.mul_le_mul_left _ h2
        _ = (N + 1) ^ 2 * N.choose (jStar + 2) := by ring
  have hshiftR : (N.choose jStar : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (N.choose j : ℝ) := by exact_mod_cast hshift
  calc (2 : ℝ) ^ (rc.Hlo * (N : ℝ) - 7)
      ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := hbase
    _ ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * (N.choose j : ℝ)) :=
        mul_le_mul_of_nonneg_left hshiftR (Nat.cast_nonneg _)
    _ = ((N + 1 : ℕ) : ℝ) ^ 3 * (N.choose j : ℝ) := by ring

/-! ## Global R4A Bit-Width / Cap Constants & Regime Active-Layer Geometry -/

/-- Prime bit-width `L0R3 n = ⌊ηR3 * n⌋ + 1` (matches `Harmonic.L0R3` verbatim). -/
def L0R3 (n : ℕ) : ℕ := 52323388 * n / 100000000 + 1

/-- Liu §5 online cap `capR3 n = 2^(⌊TR3 * n⌋ + 1)`. -/
def capR3 (n : ℕ) : ℕ := 2 ^ (4823597 * n / 10000000 + 1)

/-- Maximum bad-prime weight `sR4 rc m = 2 * ⌊rc.ρ * m⌋ + 8`. -/
def sR4 (rc : RegCert) (m : ℕ) : ℕ := 2 * (rc.ρNum * m / 1000000) + 8

/-- Active-layer predicate in regime `rc`: `k ≤ m` and `regThresh n rc.dHiNum ≤ (m + 1) * C(m, k)`. -/
def activeLayerReg (rc : RegCert) (n k : ℕ) : Prop :=
  let m := mBlockR4 n
  k ≤ m ∧ regThresh n rc.dHiNum ≤ (m + 1) * m.choose k

/-- Elementary `choose_mul_r_pow_abs_le` corollary for regime `rc`:
`C(m, k) ≤ 2^((1 + rc.lgRmixHi) * m - rc.lgRlo * |2k - m|)`. -/
theorem choose_le_r_rpow (rc : RegCert) (hrc : checkRegCert rc = true) (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) ≤
      (2 : ℝ) ^ ((1 + rc.lgRmixHi) * (m : ℝ) - rc.lgRlo * (Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) : ℝ)) := by
  have hs := checkRegCert_sound rc hrc
  have hr_pos : (0 : ℝ) < rc.r := by unfold RegCert.r; have := hs.hr_gt; positivity
  have h1 := choose_mul_r_pow_abs_le m k hk hr_pos
  have h2 : (rc.r + rc.r⁻¹) ^ m = (2 : ℝ) ^ m * ((rc.r + rc.r⁻¹) / 2) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rw [h2] at h1
  have h3 : ((rc.r + rc.r⁻¹) / 2) ^ m ≤ (2 : ℝ) ^ (rc.lgRmixHi * (m : ℝ)) := by
    rw [two_rpow_mul_nat]
    exact pow_le_pow_left₀ (by positivity) hs.hrmix_le m
  set dk := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have h4 : (2 : ℝ) ^ (rc.lgRlo * (dk : ℝ)) ≤ rc.r ^ dk := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) hs.hr_ge dk
  have hmul : (m.choose k : ℝ) * (2 : ℝ) ^ (rc.lgRlo * (dk : ℝ)) ≤
      (2 : ℝ) ^ ((1 + rc.lgRmixHi) * (m : ℝ)) := by
    rw [add_mul, one_mul, rpow_add (by norm_num), rpow_natCast]
    exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  rw [rpow_sub (by norm_num)]
  exact (le_div_iff₀ (by positivity)).mpr hmul

/-- **Elementary `γ`-Power Active-Layer Inequality (`LM08-R4A` Core Lemma)**:
Combining `choose_le_r_rpow` raised to `γ ≥ 1` with `regThresh n rc.dHiNum ≤ (m + 1) * C(m, k)`
raised to `γ - 1 ≥ 0` yields an exact upper bound on `C(m, k) * 2^{γ * lgRlo * |2k - m|}` with
ZERO Stirling approximation and ZERO binary entropy calculus! -/
theorem choose_mul_r_pow_gamma_le (rc : RegCert) (hrc : checkRegCert rc = true)
    (n k : ℕ) (hact : activeLayerReg rc n k) :
    let m := mBlockR4 n
    let dk := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
    (m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) ^ 6 *
        (2 : ℝ) ^ ((1 + rc.gam * rc.lgRmixHi) * (m : ℝ) +
          (rc.gam - 1) * ((rc.dHiNum * n / 1000000 : ℕ) : ℝ)) := by
  intro m dk
  have hs := checkRegCert_sound rc hrc
  obtain ⟨hkm, hCk_lb⟩ := hact
  have hCk_pos : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hbase := choose_le_r_rpow rc hrc m k hkm
  rw [rpow_sub (by norm_num), le_div_iff₀ (by positivity)] at hbase
  have hgam0 : (0 : ℝ) ≤ rc.gam := le_trans (by norm_num) hs.hgam_lo
  have hgam1 : (0 : ℝ) ≤ rc.gam - 1 := sub_nonneg.mpr hs.hgam_lo
  -- Step 1: Raise `C(m, k) * 2^(lgRlo * dk) ≤ 2^((1 + lgRmixHi) * m)` to `γ ≥ 1`.
  have hpow1 : ((m.choose k : ℝ) * (2 : ℝ) ^ (rc.lgRlo * (dk : ℝ))) ^ rc.gam ≤
      ((2 : ℝ) ^ ((1 + rc.lgRmixHi) * (m : ℝ))) ^ rc.gam :=
    rpow_le_rpow (by positivity) hbase hgam0
  rw [mul_rpow hCk_pos.le (by positivity), ← rpow_mul (by norm_num), ← rpow_mul (by norm_num)] at hpow1
  -- Step 2: Raise `2^(m - dHiFloor) ≤ (m + 1) * C(m, k)` to `γ - 1 ≥ 0`.
  have hd_le_m : rc.dHiNum * n / 1000000 ≤ m := by
    have h1 := hs.hd_le
    show rc.dHiNum * n / 1000000 ≤ 32879 * n / 100000
    have h2 : rc.dHiNum * n ≤ 18000 * n := Nat.mul_le_mul_right n h1
    omega
  have hCk_lbR : (2 : ℝ) ^ ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast hCk_lb
  have hpow2 : ((2 : ℝ) ^ ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ)) ^ (rc.gam - 1) ≤
      (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) ^ (rc.gam - 1) :=
    rpow_le_rpow (by positivity) hCk_lbR hgam1
  rw [mul_rpow (Nat.cast_nonneg _) hCk_pos.le, ← rpow_mul (by norm_num)] at hpow2
  -- Step 3: Factor `C(m, k)^γ = C(m, k) * C(m, k)^(γ - 1)` and cancel `C(m, k)^(γ - 1) > 0`!
  have hCk_split : (m.choose k : ℝ) ^ rc.gam = (m.choose k : ℝ) * (m.choose k : ℝ) ^ (rc.gam - 1) := by
    conv_lhs => rw [show rc.gam = 1 + (rc.gam - 1) by ring]
    rw [rpow_add hCk_pos, rpow_one]
  have hpow_m1 : ((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 6 := by
    have hm_le_n : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ n + 1 by show 32879 * n / 100000 + 1 ≤ n + 1; omega)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    calc ((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1)
        ≤ ((n + 1 : ℕ) : ℝ) ^ (rc.gam - 1) := rpow_le_rpow (Nat.cast_nonneg _) hm_le_n hgam1
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (6 : ℝ) := rpow_le_rpow_of_exponent_le hn1 (by linarith [hs.hgam_hi])
      _ = ((n + 1 : ℕ) : ℝ) ^ 6 := by norm_cast
  have hCkg_pos : (0 : ℝ) < (m.choose k : ℝ) ^ (rc.gam - 1) := rpow_pos_of_pos hCk_pos _
  have hsubR : ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) = (m : ℝ) - ((rc.dHiNum * n / 1000000 : ℕ) : ℝ) :=
    Nat.cast_sub hd_le_m
  -- Multiply both sides of the target by `2^((m - dHiFloor)*(γ-1))`? Even simpler: divide by `C(m,k)^(γ-1)`!
  have hcomb : (m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ)) *
        (2 : ℝ) ^ (((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) * (rc.gam - 1)) ≤
      ((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1) * (2 : ℝ) ^ (((1 + rc.lgRmixHi) * (m : ℝ)) * rc.gam) := by
    have hmul_le : (m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ)) *
          (2 : ℝ) ^ (((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) * (rc.gam - 1)) ≤
        (m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ)) *
          (((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1) * (m.choose k : ℝ) ^ (rc.gam - 1)) :=
      mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have hre : (m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ)) *
          (((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1) * (m.choose k : ℝ) ^ (rc.gam - 1)) =
        ((m + 1 : ℕ) : ℝ) ^ (rc.gam - 1) *
          ((m.choose k : ℝ) ^ rc.gam * (2 : ℝ) ^ (rc.lgRlo * (dk : ℝ) * rc.gam)) := by
      rw [hCk_split, show rc.gam * rc.lgRlo * (dk : ℝ) = rc.lgRlo * (dk : ℝ) * rc.gam by ring]; ring
    exact hmul_le.trans (by rw [hre]; exact mul_le_mul_of_nonneg_left hpow1 (by positivity))
  have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ (((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) * (rc.gam - 1)) := by positivity
  rw [← le_div_iff₀ hdiv_pos] at hcomb
  refine hcomb.trans ?_
  rw [mul_div_assoc, ← rpow_sub (by norm_num), hsubR]
  have hexp_eq : (1 + rc.lgRmixHi) * (m : ℝ) * rc.gam -
        ((m : ℝ) - ((rc.dHiNum * n / 1000000 : ℕ) : ℝ)) * (rc.gam - 1) =
      (1 + rc.gam * rc.lgRmixHi) * (m : ℝ) + (rc.gam - 1) * ((rc.dHiNum * n / 1000000 : ℕ) : ℝ) := by ring
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_right hpow_m1 (by positivity)

theorem activeLayerReg_dev (rc : RegCert) (hrc : checkRegCert rc = true)
    (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerReg rc n k) :
    100 * Int.natAbs ((2 * (k : ℤ)) - (mBlockR4 n : ℤ)) ≤ 29 * mBlockR4 n := by
  have hs := checkRegCert_sound rc hrc
  set m := mBlockR4 n with hm_def
  obtain ⟨hkm, hCk⟩ := hact
  have hm_eq : m = 32879 * n / 100000 := rfl
  have hm_ge : 32879 ≤ m := by omega
  set d := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have hCk_ub := choose_le_r_rpow rc hrc m k hkm
  have hCkR : (2 : ℝ) ^ (m - rc.dHiNum * n / 1000000) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast hCk
  have hm1_pow : (m + 1 : ℕ) ≤ 2 ^ (m / 2000) := by
    have haux : ∀ t : ℕ, 16 ≤ t → 2000 * t + 2001 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih => rw [pow_succ]; omega
    have := haux (m / 2000) (by omega)
    omega
  have hm1R : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m / 2000 : ℕ) : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast hm1_pow
  have hcomb : (2 : ℝ) ^ ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((m / 2000 : ℕ) : ℝ) + ((1 + rc.lgRmixHi) * (m : ℝ) - rc.lgRlo * (d : ℝ))) := by
    rw [rpow_add (by norm_num), rpow_natCast]
    exact hCkR.trans (mul_le_mul hm1R hCk_ub (Nat.cast_nonneg _) (by positivity))
  have hexp : ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) ≤
      ((m / 2000 : ℕ) : ℝ) + ((1 + rc.lgRmixHi) * (m : ℝ) - rc.lgRlo * (d : ℝ)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hcomb
  have hd_le_m : rc.dHiNum * n / 1000000 ≤ m := by
    have h1 : rc.dHiNum * n ≤ 18000 * n := Nat.mul_le_mul_right n hs.hd_le
    omega
  have hsub : ((m - rc.dHiNum * n / 1000000 : ℕ) : ℝ) = (m : ℝ) - ((rc.dHiNum * n / 1000000 : ℕ) : ℝ) :=
    Nat.cast_sub hd_le_m
  rw [hsub] at hexp
  have hd_R : ((rc.dHiNum * n / 1000000 : ℕ) : ℝ) ≤ rc.dHi * (n : ℝ) := by
    unfold RegCert.dHi
    have h1 := Nat.cast_div_le (α := ℝ) (m := rc.dHiNum * n) (n := 1000000)
    push_cast at h1; linarith
  have hm_loR : μR3 * (n : ℝ) - 1 ≤ (m : ℝ) := by
    unfold μR3
    have hlt := Nat.lt_div_mul_add (a := 32879 * n) (show 0 < 100000 by norm_num)
    have hR : ((32879 * n : ℕ) : ℝ) < (m : ℝ) * 100000 + 100000 := by exact_mod_cast hlt
    push_cast at hR; linarith
  have hd_m : rc.dHi * (n : ℝ) ≤ (rc.dHi / μR3) * (m : ℝ) + 1 := by
    have hμ0 : (0 : ℝ) < μR3 := by unfold μR3; norm_num
    have hd_nn : (0 : ℝ) ≤ rc.dHi := by unfold RegCert.dHi; positivity
    have hd_le1 : rc.dHi ≤ 18 / 1000 := by
      unfold RegCert.dHi
      have hd' : (rc.dHiNum : ℝ) ≤ 18000 := by exact_mod_cast hs.hd_le
      linarith only [hd']
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) / μR3 := (le_div_iff₀ hμ0).mpr (by linarith)
    calc rc.dHi * (n : ℝ) ≤ rc.dHi * (((m : ℝ) + 1) / μR3) := mul_le_mul_of_nonneg_left hn_le hd_nn
      _ = (rc.dHi / μR3) * (m : ℝ) + rc.dHi / μR3 := by ring
      _ ≤ (rc.dHi / μR3) * (m : ℝ) + 1 := by
        have : rc.dHi / μR3 ≤ 1 := (div_le_one hμ0).mpr (by unfold μR3; linarith)
        linarith
  have hm2000 : ((m / 2000 : ℕ) : ℝ) + 1 ≤ (m : ℝ) / 1000 := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := m) (n := 2000)
    have h2 : (32879 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    push_cast at h1; linarith
  have hdev_m : rc.lgRlo * (d : ℝ) ≤ (rc.dHi / μR3 + 1 / 1000 + rc.lgRmixHi) * (m : ℝ) := by
    linarith [hexp, hd_R, hd_m, hm2000]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlg_pos : 0 < rc.lgRlo := hs.hlgRlo_pos
  have hcomb2 : rc.lgRlo * (d : ℝ) ≤ ((29 / 100 : ℝ) * rc.lgRlo) * (m : ℝ) :=
    hdev_m.trans (mul_le_mul_of_nonneg_right hs.hDev hm0)
  have hfinal : (100 : ℝ) * (d : ℝ) ≤ 29 * (m : ℝ) := by nlinarith
  exact_mod_cast hfinal

theorem activeLayerReg_params (rc : RegCert) (hrc : checkRegCert rc = true)
    (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerReg rc n k) :
    let cfg := cfgOfReg rc
    let m := mBlockR4 n
    let m₁ := m1Layer cfg m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfg m k
    let j₂ := j2Layer cfg m k
    m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧
      k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR4 rc m ∧
      Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * rc.ρNum / 1000000 : ℕ) : ℤ)) ≤ 2 ∧
      (1000000 - 2 * rc.ρNum) * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤
        1000000 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + (1000000 - 2 * rc.ρNum) := by
  have hs := checkRegCert_sound rc hrc
  have hdev := activeLayerReg_dev rc hrc n k hn hact
  have hkm : k ≤ mBlockR4 n := hact.1
  have hm_ge : 32879 ≤ mBlockR4 n := by show 32879 ≤ 32879 * n / 100000; omega
  have hρ_lo : 15000 ≤ rc.ρNum := hs.hρ_lo
  have hρ_hi : rc.ρNum ≤ 45000 := hs.hρ_hi
  set ρN := rc.ρNum
  set P := 1000000 - ρN
  set D := 1000000 - 2 * ρN
  have hD_pos : 0 < 2 * D := by omega
  have hD_lo : 910000 ≤ D := by omega
  have hD_hi : D ≤ 970000 := by omega
  generalize hm_eq : mBlockR4 n = m at hdev hkm hm_ge ⊢
  have hk_lo : 71 * m ≤ 200 * k := by omega
  have hk_hi : 200 * k ≤ 129 * m := by omega
  have hm1_def : m1Layer (cfgOfReg rc) m k = (2 * (P * m - 1000000 * k) + D) / (2 * D) := by
    unfold m1Layer cfgOfReg; rfl
  have hj1_def : j1Layer (cfgOfReg rc) m k = (m1Layer (cfgOfReg rc) m k + 1) * ρN / 1000000 := by
    unfold j1Layer cfgOfReg; rfl
  have hm1_mul_lo : (2 * D) * m1Layer (cfgOfReg rc) m k ≤ 2 * (P * m - 1000000 * k) + D := by
    rw [hm1_def]; exact Nat.mul_div_le _ _
  have hm1_mul_hi : 2 * (P * m - 1000000 * k) + D < (2 * D) * (m1Layer (cfgOfReg rc) m k + 1) := by
    rw [hm1_def]; exact Nat.lt_mul_div_succ _ hD_pos
  have hj1_lo : 1000000 * j1Layer (cfgOfReg rc) m k ≤ (m1Layer (cfgOfReg rc) m k + 1) * ρN := by
    rw [hj1_def]; exact Nat.mul_div_le _ _
  have hj1_hi : (m1Layer (cfgOfReg rc) m k + 1) * ρN < 1000000 * (j1Layer (cfgOfReg rc) m k + 1) := by
    rw [hj1_def]; exact Nat.lt_mul_div_succ _ (by norm_num)
  have hj2_def : j2Layer (cfgOfReg rc) m k = j1Layer (cfgOfReg rc) m k + (m - m1Layer (cfgOfReg rc) m k) - k := rfl
  have hs0_hi : ρN * m < 1000000 * (ρN * m / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  have hj2s_lo : 1000000 * ((m - m1Layer (cfgOfReg rc) m k + 1) * ρN / 1000000) ≤
      (m - m1Layer (cfgOfReg rc) m k + 1) * ρN := Nat.mul_div_le _ _
  have hj2s_hi : (m - m1Layer (cfgOfReg rc) m k + 1) * ρN <
      1000000 * ((m - m1Layer (cfgOfReg rc) m k + 1) * ρN / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  have h34_le : 100 * (34 * m / 100) ≤ 34 * m := Nat.mul_div_le _ _
  have h66_hi : 66 * m < 100 * (66 * m / 100 + 1) := Nat.lt_mul_div_succ _ (by norm_num)
  dsimp only [sR4]
  rw [hj2_def]
  change m1Layer (cfgOfReg rc) m k ≤ m ∧ _
  generalize m1Layer (cfgOfReg rc) m k = m₁ at hm1_mul_lo hm1_mul_hi hj1_lo hj1_hi hj2s_lo hj2s_hi ⊢
  generalize j1Layer (cfgOfReg rc) m k = j₁ at hj1_lo hj1_hi ⊢
  generalize (m - m₁ + 1) * ρN / 1000000 = j2s at hj2s_lo hj2s_hi ⊢
  generalize ρN * m / 1000000 = s0 at hs0_hi ⊢
  generalize 34 * m / 100 = m34 at h34_le ⊢
  generalize 66 * m / 100 = m66 at h66_hi ⊢
  have hnum_pos : 1000000 * k ≤ P * m := by
    have hP_lo : 955000 ≤ P := by omega
    have h1 : 955000 * m ≤ P * m := Nat.mul_le_mul_right m hP_lo
    omega
  have hP_Z : (P : ℤ) = 1000000 - (ρN : ℤ) := by
    dsimp only [P]; rw [Int.ofNat_sub (by omega : ρN ≤ 1000000)]; push_cast; rfl
  have hD_Z : (D : ℤ) = 1000000 - 2 * (ρN : ℤ) := by
    dsimp only [D]; rw [Int.ofNat_sub (by omega : 2 * ρN ≤ 1000000)]; push_cast; rfl
  have hm1_z1 : (2 * (D : ℤ)) * (m₁ : ℤ) ≤ 2 * ((P : ℤ) * (m : ℤ) - 1000000 * (k : ℤ)) + (D : ℤ) := by
    have hsub : ((P * m - 1000000 * k : ℕ) : ℤ) = (P : ℤ) * (m : ℤ) - 1000000 * (k : ℤ) := by
      rw [Int.ofNat_sub hnum_pos]; push_cast; rfl
    have hle : (((2 * D) * m₁ : ℕ) : ℤ) ≤ ((2 * (P * m - 1000000 * k) + D : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hm1_mul_lo
    push_cast at hle; rw [hsub] at hle; exact hle
  have hm1_z2 : 2 * ((P : ℤ) * (m : ℤ) - 1000000 * (k : ℤ)) + (D : ℤ) < (2 * (D : ℤ)) * ((m₁ : ℤ) + 1) := by
    have hsub : ((P * m - 1000000 * k : ℕ) : ℤ) = (P : ℤ) * (m : ℤ) - 1000000 * (k : ℤ) := by
      rw [Int.ofNat_sub hnum_pos]; push_cast; rfl
    have hlt : ((2 * (P * m - 1000000 * k) + D : ℕ) : ℤ) < (((2 * D) * (m₁ + 1) : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr hm1_mul_hi
    push_cast at hlt; rw [hsub] at hlt; exact hlt
  have hDZ_lo : (910000 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_lo
  have hDZ_hi : (D : ℤ) ≤ 970000 := by exact_mod_cast hD_hi
  have hρZ_lo : (15000 : ℤ) ≤ (ρN : ℤ) := by exact_mod_cast hρ_lo
  have hρZ_hi : (ρN : ℤ) ≤ 45000 := by exact_mod_cast hρ_hi
  have hm_geZ : (32879 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
  have hk_loZ : (71 : ℤ) * (m : ℤ) ≤ 200 * (k : ℤ) := by exact_mod_cast hk_lo
  have hk_hiZ : (200 : ℤ) * (k : ℤ) ≤ 129 * (m : ℤ) := by exact_mod_cast hk_hi
  have h34Z : (100 : ℤ) * (m34 : ℤ) ≤ 34 * (m : ℤ) := by exact_mod_cast h34_le
  have h66Z : (66 : ℤ) * (m : ℤ) < 100 * ((m66 : ℤ) + 1) := by exact_mod_cast h66_hi
  -- Exact identity: `2 * (P * m - 10^6 * k) = D * m - 10^6 * (2 * k - m)`!
  have hident : 2 * ((P : ℤ) * (m : ℤ) - 1000000 * (k : ℤ)) =
      (D : ℤ) * (m : ℤ) - 1000000 * (2 * (k : ℤ) - (m : ℤ)) := by rw [hP_Z, hD_Z]; ring
  rw [hident] at hm1_z1 hm1_z2
  have hdev_m1Z : (D : ℤ) * |(2 * (m₁ : ℤ)) - (m : ℤ)| ≤ 1000000 * |(2 * (k : ℤ)) - (m : ℤ)| + (D : ℤ) := by
    have h3 : |(D : ℤ) * (2 * (m₁ : ℤ) - (m : ℤ))| ≤ 1000000 * |(2 * (k : ℤ)) - (m : ℤ)| + (D : ℤ) := by
      rw [abs_le]
      have h1 := neg_abs_le ((2 * (k : ℤ)) - (m : ℤ))
      have h2 := le_abs_self ((2 * (k : ℤ)) - (m : ℤ))
      constructor <;> linarith only [hm1_z1, hm1_z2, h1, h2]
    rwa [abs_mul, abs_of_pos (by linarith only [hDZ_lo] : (0 : ℤ) < (D : ℤ))] at h3
  have hdev_m1 : D * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤
      1000000 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + D := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hdev_m1Z
    exact_mod_cast hdev_m1Z
  have habs_kZ : |(2 * (k : ℤ)) - (m : ℤ)| * 100 ≤ 29 * (m : ℤ) := by
    rcases abs_cases ((2 * (k : ℤ)) - (m : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith only [hk_loZ, hk_hiZ]
  have habs_m1Z : 100 * |(2 * (m₁ : ℤ)) - (m : ℤ)| ≤ 32 * (m : ℤ) := by
    nlinarith only [hdev_m1Z, habs_kZ, hDZ_lo, hDZ_hi, hm_geZ, abs_nonneg ((2 * (m₁ : ℤ)) - (m : ℤ))]
  have hm1_bd_lo : 34 * (m : ℤ) ≤ 100 * (m₁ : ℤ) := by
    have := neg_abs_le ((2 * (m₁ : ℤ)) - (m : ℤ)); linarith only [habs_m1Z, this]
  have hm1_bd_hi : 100 * (m₁ : ℤ) ≤ 66 * (m : ℤ) := by
    have := le_abs_self ((2 * (m₁ : ℤ)) - (m : ℤ)); linarith only [habs_m1Z, this]
  have hm1_le : m₁ ≤ m := by exact_mod_cast (show (m₁ : ℤ) ≤ (m : ℤ) by linarith only [hm1_bd_hi, hm_geZ])
  have hm1_lo : m34 ≤ m₁ := by exact_mod_cast (show (m34 : ℤ) ≤ (m₁ : ℤ) by linarith only [hm1_bd_lo, h34Z])
  have hm1_hi : m₁ ≤ m66 := by exact_mod_cast (show (m₁ : ℤ) ≤ (m66 : ℤ) by linarith only [hm1_bd_hi, h66Z])
  have hj1_z1 : (1000000 : ℤ) * (j₁ : ℤ) ≤ ((m₁ : ℤ) + 1) * (ρN : ℤ) := by exact_mod_cast hj1_lo
  have hj1_z2 : ((m₁ : ℤ) + 1) * (ρN : ℤ) < (1000000 : ℤ) * ((j₁ : ℤ) + 1) := by exact_mod_cast hj1_hi
  have hj2s_z1 : (1000000 : ℤ) * (j2s : ℤ) ≤ ((m : ℤ) - (m₁ : ℤ) + 1) * (ρN : ℤ) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have hle : ((1000000 * j2s : ℕ) : ℤ) ≤ (((m - m₁ + 1) * ρN : ℕ) : ℤ) := Int.ofNat_le.mpr hj2s_lo
    push_cast at hle; rw [hsub] at hle; exact hle
  have hj2s_z2 : ((m : ℤ) - (m₁ : ℤ) + 1) * (ρN : ℤ) < (1000000 : ℤ) * ((j2s : ℤ) + 1) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have hlt : (((m - m₁ + 1) * ρN : ℕ) : ℤ) < ((1000000 * (j2s + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hj2s_hi
    push_cast at hlt; rw [hsub] at hlt; exact hlt
  have hs0_z : (ρN : ℤ) * (m : ℤ) < (1000000 : ℤ) * ((s0 : ℤ) + 1) := by exact_mod_cast hs0_hi
  have hm1_nn : (0 : ℤ) ≤ (m₁ : ℤ) := Int.natCast_nonneg _
  have hj1_le_m1 : j₁ ≤ m₁ := by
    have : (1000000 : ℤ) * (j₁ : ℤ) ≤ 1000000 * (m₁ : ℤ) := by
      nlinarith only [hj1_z1, hρZ_hi, hm1_bd_lo, hm_geZ]
    exact_mod_cast (show (j₁ : ℤ) ≤ (m₁ : ℤ) by linarith only [this])
  have hj1_le_k : j₁ ≤ k := by
    have : (1000000 : ℤ) * (j₁ : ℤ) ≤ 1000000 * (k : ℤ) := by
      nlinarith only [hj1_z1, hρZ_hi, hm1_bd_hi, hk_loZ, hm_geZ]
    exact_mod_cast (show (j₁ : ℤ) ≤ (k : ℤ) by linarith only [this])
  have hj1m2_ge_k : k ≤ j₁ + (m - m₁) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have h1 : (2000000 : ℤ) * (k : ℤ) ≤ 2000000 * ((j₁ : ℤ) + ((m : ℤ) - (m₁ : ℤ))) := by
      -- From `hm1_z1`: `2*D*m₁ ≤ D*m - 10^6*(2k - m) + D`
      -- `⇒ 2*10^6*k ≤ 2*10^6*(m - m₁) + 2*ρN*(2*m₁ - m) + D`
      -- and `2*10^6*j₁ > 2*ρN*(m₁ + 1) - 2*10^6`, while `(m - m₁) ≥ 0.34 m`, `ρN*(m - m₁) ≥ 0.015*0.34 m > 5000`!
      have he : (2000000 : ℤ) * (k : ℤ) ≤ 2000000 * ((m : ℤ) - (m₁ : ℤ)) + 2 * (ρN : ℤ) * (2 * (m₁ : ℤ) - (m : ℤ)) + (D : ℤ) := by
        rw [hD_Z] at hm1_z1 ⊢; linarith only [hm1_z1]
      nlinarith only [he, hj1_z2, hρZ_lo, hρZ_hi, hDZ_hi, hm1_bd_hi, hm_geZ]
    have : (k : ℤ) ≤ (j₁ : ℤ) + ((m - m₁ : ℕ) : ℤ) := by rw [hsub]; linarith only [h1]
    exact_mod_cast this
  have hj2_le_m2 : j₁ + (m - m₁) - k ≤ m - m₁ := by clear * - hj1_le_k; omega
  have hk_eq : k = j₁ + (m - m₁ - (j₁ + (m - m₁) - k)) := by clear * - hj1_le_k hj1m2_ge_k; omega
  have h7 : ((j₁ + (m - m₁) - k : ℕ) : ℤ) = (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    rw [Int.ofNat_sub hj1m2_ge_k, Nat.cast_add, hsub]; ring
  -- Tight `j₂ - j2s ∈ [-2, 2]`:
  -- Notice `2*10^6*(j₁ + m - m₁ - k) = 2*10^6*j₁ + (2*(10^6 - 2*ρN)*m₁ - ...)`
  have hlo : (-2 : ℤ) ≤ (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ) := by
    have he1 : (2 * (D : ℤ)) * (m₁ : ℤ) - (D : ℤ) * (m : ℤ) + 1000000 * (2 * (k : ℤ) - (m : ℤ)) ≤ (D : ℤ) := by
      linarith only [hm1_z1]
    rw [hD_Z] at he1
    nlinarith only [he1, hj1_z2, hj2s_z1, hρZ_lo, hρZ_hi]
  have hhi : (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ) ≤ 2 := by
    have he2 : -(D : ℤ) < (2 * (D : ℤ)) * (m₁ : ℤ) - (D : ℤ) * (m : ℤ) + 1000000 * (2 * (k : ℤ) - (m : ℤ)) := by
      linarith only [hm1_z2]
    rw [hD_Z] at he2
    nlinarith only [he2, hj1_z1, hj2s_z2, hρZ_lo, hρZ_hi]
  have hnear2 : Int.natAbs (((j₁ + (m - m₁) - k : ℕ) : ℤ) - (j2s : ℤ)) ≤ 2 := by
    rw [h7]
    have habs : |(j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ)| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  have hs_bd : 2 * (j₁ + (j₁ + (m - m₁) - k)) ≤ 2 * s0 + 8 := by
    have hle : (2 : ℤ) * ((j₁ : ℤ) + ((j₁ + (m - m₁) - k : ℕ) : ℤ)) ≤ 2 * (s0 : ℤ) + 8 := by
      rw [h7]; nlinarith only [hj1_z1, hj2s_z1, hs0_z, hhi, hρZ_hi]
    exact_mod_cast hle
  exact ⟨hm1_le, hm1_lo, hm1_hi, hj1_le_m1, hj1_le_k, hj2_le_m2, hk_eq, hs_bd, hnear2, hdev_m1⟩

theorem activeLayerReg_K_bounds (rc : RegCert) (hrc : checkRegCert rc = true)
    (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerReg rc n k) :
    let cfg := cfgOfReg rc
    let m := mBlockR4 n
    let m₁ := m1Layer cfg m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfg m k
    let j₂ := j2Layer cfg m k
    let K := m₁.choose j₁ * m₂.choose j₂
    1 ≤ K ∧ K ≤ 2 ^ L0R3 n ∧
      2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ ∧ 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := by
  intro cfg m m₁ m₂ j₁ j₂ K
  have hs := checkRegCert_sound rc hrc
  have hp := activeLayerReg_params rc hrc n k hn hact
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hnear2, _⟩ := hp
  change m₁ ≤ m at hm1
  change 34 * m / 100 ≤ m₁ at hm1lo
  change m₁ ≤ 66 * m / 100 at hm1hi
  change j₁ ≤ m₁ at hj1
  change j₂ ≤ m₂ at hj2
  change Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * rc.ρNum / 1000000 : ℕ) : ℤ)) ≤ 2 at hnear2
  have hm_eq : m = 32879 * n / 100000 := rfl
  have hm2_eq : m₂ = m - m₁ := rfl
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.choose_pos hj1) (Nat.choose_pos hj2)
  have hD_aux : ∀ (N j : ℕ), 10000 ≤ N → j ≤ N →
      Int.natAbs ((j : ℤ) - (((N + 1) * rc.ρNum / 1000000 : ℕ) : ℤ)) ≤ 2 →
      2 ^ j * N.choose j ≤ 2 ^ N := by
    intro N j hN hj hjn
    have hC := choose_le_rho_rpow rc hrc N j hj
    have hR : (2 : ℝ) ^ j * (N.choose j : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
      have hmul : (2 : ℝ) ^ j * (N.choose j : ℝ) ≤
          (2 : ℝ) ^ ((j : ℝ) + (rc.Hhi * (N : ℝ) + 6 * |(j : ℝ) - rc.ρ * (N : ℝ)|)) := by
        rw [rpow_add (by norm_num), rpow_natCast]
        exact mul_le_mul_of_nonneg_left hC (by positivity)
      refine hmul.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hN0 : (10000 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 := Nat.mul_div_le ((N + 1) * rc.ρNum) 1000000
      have h2 := Nat.lt_mul_div_succ ((N + 1) * rc.ρNum) (by norm_num : 0 < 1000000)
      set j0 := (N + 1) * rc.ρNum / 1000000
      have hjn_lo : (j0 : ℝ) - 2 ≤ (j : ℝ) := by
        have : (j0 : ℤ) - 2 ≤ (j : ℤ) := by clear * - hjn; omega
        exact_mod_cast this
      have hjn_hi : (j : ℝ) ≤ (j0 : ℝ) + 2 := by
        have : (j : ℤ) ≤ (j0 : ℤ) + 2 := by clear * - hjn; omega
        exact_mod_cast this
      have h1R : 1000000 * (j0 : ℝ) ≤ ((N : ℝ) + 1) * (rc.ρNum : ℝ) := by exact_mod_cast h1
      have h2R : ((N : ℝ) + 1) * (rc.ρNum : ℝ) < 1000000 * ((j0 : ℝ) + 1) := by exact_mod_cast h2
      have hρ_le1 : rc.ρ ≤ 1 := by
        unfold RegCert.ρ
        have hρ' : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
        linarith only [hρ']
      have habs : |(j : ℝ) - rc.ρ * (N : ℝ)| ≤ 4 := by
        unfold RegCert.ρ at hρ_le1 ⊢
        rw [abs_le]; constructor <;> linarith
      nlinarith [hs.hHhi_half, habs, hN0, le_abs_self ((j : ℝ) - rc.ρ * (N : ℝ))]
    rw [rpow_natCast] at hR
    exact_mod_cast hR
  have hm1_ge : 10000 ≤ m₁ := by clear * - hn hm_eq hm1lo; omega
  have hm2_ge : 10000 ≤ m₂ := by clear * - hn hm_eq hm1 hm1hi hm2_eq; omega
  have hj1_eq : j₁ = (m₁ + 1) * rc.ρNum / 1000000 := rfl
  have hD1 : 2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ := hD_aux m₁ j₁ hm1_ge hj1 (by rw [hj1_eq]; simp)
  have hD2 : 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := hD_aux m₂ j₂ hm2_ge hj2 hnear2
  have hKL0 : K ≤ 2 ^ L0R3 n := by
    have hK_m : K ≤ 2 ^ m := by
      calc K = m₁.choose j₁ * m₂.choose j₂ := rfl
        _ ≤ (2 ^ j₁ * m₁.choose j₁) * (2 ^ j₂ * m₂.choose j₂) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
        _ ≤ 2 ^ m₁ * 2 ^ m₂ := Nat.mul_le_mul hD1 hD2
        _ = 2 ^ m := by rw [← pow_add, show m₁ + m₂ = m by clear * - hm1 hm2_eq; omega]
    refine hK_m.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold L0R3
    have h1 := Nat.mul_div_le (32879 * n) 100000
    have h2 : 52323388 * n < 100000000 * (52323388 * n / 100000000 + 1) :=
      Nat.lt_mul_div_succ _ (by norm_num)
    rw [← hm_eq] at h1
    clear * - h1 h2; omega
  exact ⟨hK1, hKL0, hD1, hD2⟩

/-! ## Clipping regime characterization for `e1Layer (cfgOfReg rc)` -/

private theorem e1LayerReg_cases (rc : RegCert) (n m k : ℕ) :
    let cfg := cfgOfReg rc
    let f := n - 3 * m
    let m₁ := m1Layer cfg m k
    let e₁ := e1Layer cfg n m k
    let e₂ := f - e₁
    e₁ ≤ f ∧
    (((e₁ : ℝ) ≤ (f : ℝ) / 2 - rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2 ∧
      (e₂ : ℝ) ≤ (f : ℝ) / 2 + rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = 0 ∧ 2 * m₁ ≥ m ∧ (f : ℝ) / 2 ≤ rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = f ∧ 2 * m₁ < m ∧ (f : ℝ) / 2 ≤ rc.B0 * ((m : ℝ) / 2 - (m₁ : ℝ)) + 2)) := by
  intro cfg f m₁ e₁ e₂
  have he1_def : e₁ =
      if 2 * m₁ ≥ m then
        let sh := rc.B0Num * (2 * m₁ - m) / 2000000
        if sh ≥ f / 2 then 0 else f / 2 - sh
      else
        min f (f / 2 + rc.B0Num * (m - 2 * m₁) / 2000000) := by
    dsimp only [e₁, m₁, f, e1Layer, cfg, cfgOfReg]; norm_num
  have he1_le_f : e₁ ≤ f := by
    rw [he1_def]
    split_ifs
    · dsimp only; split_ifs <;> [exact Nat.zero_le _; exact Nat.sub_le_of_le_add (by omega)]
    · exact min_le_left _ _
  have he2_R : (e₂ : ℝ) = (f : ℝ) - (e₁ : ℝ) := Nat.cast_sub he1_le_f
  have hf2_lo : (f : ℝ) / 2 - 1 ≤ ((f / 2 : ℕ) : ℝ) := by
    have hlt := Nat.lt_div_mul_add (a := f) (show 0 < 2 by norm_num)
    have hR : (f : ℝ) < ((f / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast hlt
    linarith
  have hf2_hi : ((f / 2 : ℕ) : ℝ) ≤ (f : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := f) (n := 2); push_cast at this; exact this
  refine ⟨he1_le_f, ?_⟩
  by_cases hge : 2 * m₁ ≥ m
  · have he1_ge : e₁ = if rc.B0Num * (2 * m₁ - m) / 2000000 ≥ f / 2 then 0 else f / 2 - rc.B0Num * (2 * m₁ - m) / 2000000 := by
      rw [he1_def, ite_eq_left_iff.mpr (fun h => absurd hge h)]
    set sh := rc.B0Num * (2 * m₁ - m) / 2000000
    have hsub' : ((2 * m₁ - m : ℕ) : ℝ) = 2 * (m₁ : ℝ) - (m : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (show m ≤ 2 * m₁ by clear * - hge; omega); push_cast at this; exact this
    have hsh_hi : (sh : ℝ) ≤ rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := rc.B0Num * (2 * m₁ - m)) (n := 2000000)
      push_cast at h1; rw [hsub'] at h1; unfold RegCert.B0; linarith
    have hsh_lo : rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) - 1 ≤ (sh : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := rc.B0Num * (2 * m₁ - m)) (show 0 < 2000000 by norm_num)
      have hR : ((rc.B0Num * (2 * m₁ - m) : ℕ) : ℝ) < (sh : ℝ) * 2000000 + 2000000 := by exact_mod_cast hlt
      push_cast at hR; rw [hsub'] at hR; unfold RegCert.B0; linarith
    by_cases hclip : sh ≥ f / 2
    · right; left
      have he1_0 : e₁ = 0 := by rw [he1_ge, ite_eq_left_iff.mpr (fun h => absurd hclip h)]
      have hclipR : ((f / 2 : ℕ) : ℝ) ≤ (sh : ℝ) := by exact_mod_cast hclip
      exact ⟨he1_0, hge, by linarith⟩
    · left
      have he1_val : e₁ = f / 2 - sh := by rw [he1_ge, ite_eq_right_iff.mpr (fun h => absurd h hclip)]
      have he1R : (e₁ : ℝ) = ((f / 2 : ℕ) : ℝ) - (sh : ℝ) := by
        rw [he1_val]; exact Nat.cast_sub (by clear * - hclip; omega : sh ≤ f / 2)
      rw [he2_R, he1R]; constructor <;> linarith
  · have he1_lt : e₁ = min f (f / 2 + rc.B0Num * (m - 2 * m₁) / 2000000) := by
      rw [he1_def, ite_eq_right_iff.mpr (fun h => absurd h hge)]
    set sh := rc.B0Num * (m - 2 * m₁) / 2000000
    have hsub' : ((m - 2 * m₁ : ℕ) : ℝ) = (m : ℝ) - 2 * (m₁ : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (show 2 * m₁ ≤ m by clear * - hge; omega); push_cast at this; exact this
    have hsh_hi : (sh : ℝ) ≤ rc.B0 * ((m : ℝ) / 2 - (m₁ : ℝ)) := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := rc.B0Num * (m - 2 * m₁)) (n := 2000000)
      push_cast at h1; rw [hsub'] at h1; unfold RegCert.B0; linarith
    have hsh_lo : rc.B0 * ((m : ℝ) / 2 - (m₁ : ℝ)) - 1 ≤ (sh : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := rc.B0Num * (m - 2 * m₁)) (show 0 < 2000000 by norm_num)
      have hR : ((rc.B0Num * (m - 2 * m₁) : ℕ) : ℝ) < (sh : ℝ) * 2000000 + 2000000 := by exact_mod_cast hlt
      push_cast at hR; rw [hsub'] at hR; unfold RegCert.B0; linarith
    by_cases hclip : f ≤ f / 2 + sh
    · right; right
      have he1_f : e₁ = f := by rw [he1_lt]; exact min_eq_left hclip
      have hclipR : (f : ℝ) ≤ ((f / 2 : ℕ) : ℝ) + (sh : ℝ) := by exact_mod_cast hclip
      exact ⟨he1_f, by clear * - hge; omega, by linarith⟩
    · left
      have he1_val : e₁ = f / 2 + sh := by rw [he1_lt]; exact min_eq_right (by clear * - hclip; omega)
      have he1R : (e₁ : ℝ) = ((f / 2 : ℕ) : ℝ) + (sh : ℝ) := by rw [he1_val]; push_cast; rfl
      rw [he2_R, he1R]; constructor <;> linarith

/-! ## Expected retained list bound on both sides (Uniform Across All 14 Regimes!) -/

theorem activeLayerReg_retained_core (rc : RegCert) (hrc : checkRegCert rc = true)
    (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerReg rc n k) :
    let cfg := cfgOfReg rc
    let m := mBlockR4 n
    let m₁ := m1Layer cfg m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfg m k
    let j₂ := j2Layer cfg m k
    let e₁ := e1Layer cfg n m k
    let e₂ := (n - 3 * m) - e₁
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
      (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ)) ∧
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ) ≤
      (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ)) := by
  intro cfg m m₁ m₂ j₁ j₂ e₁ e₂
  have hs := checkRegCert_sound rc hrc
  set f := n - 3 * m
  have hp := activeLayerReg_params rc hrc n k hn hact
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hnear2, hdev_m1⟩ := hp
  change m₁ ≤ m at hm1
  change 34 * m / 100 ≤ m₁ at hm1lo
  change m₁ ≤ 66 * m / 100 at hm1hi
  change j₁ ≤ m₁ at hj1
  change j₂ ≤ m₂ at hj2
  change Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * rc.ρNum / 1000000 : ℕ) : ℤ)) ≤ 2 at hnear2
  change (1000000 - 2 * rc.ρNum) * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤
      1000000 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + (1000000 - 2 * rc.ρNum) at hdev_m1
  have hc := e1LayerReg_cases rc n m k
  obtain ⟨he1_le_f, he1_cases⟩ := hc
  change e₁ ≤ f at he1_le_f
  change ((e₁ : ℝ) ≤ (f : ℝ) / 2 - rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2 ∧
      (e₂ : ℝ) ≤ (f : ℝ) / 2 + rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = 0 ∧ 2 * m₁ ≥ m ∧ (f : ℝ) / 2 ≤ rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = f ∧ 2 * m₁ < m ∧ (f : ℝ) / 2 ≤ rc.B0 * ((m : ℝ) / 2 - (m₁ : ℝ)) + 2) at he1_cases
  have hm_eq : m = 32879 * n / 100000 := rfl
  have hm2_eq : m₂ = m - m₁ := rfl
  have hj1_eq : j₁ = (m₁ + 1) * rc.ρNum / 1000000 := rfl
  have hK1_pos : (0 : ℝ) < m₁.choose j₁ := by exact_mod_cast Nat.choose_pos hj1
  have hK2_pos : (0 : ℝ) < m₂.choose j₂ := by exact_mod_cast Nat.choose_pos hj2
  have hm1_le_n : ((m₁ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m₁ + 1 ≤ n + 1 by clear * - hm1 hm_eq; omega)
  have hm2_le_n : ((m₂ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m₂ + 1 ≤ n + 1 by clear * - hm2_eq hm_eq; omega)
  have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hinv1 : 1 / (m₁.choose j₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - rc.Hlo * (m₁ : ℝ)) := by
    have hK1_lb := choose_modal_ge_rpow rc hrc m₁ (by clear * - hn hm_eq hm1lo; omega)
    have h1 : (2 : ℝ) ^ (rc.Hlo * (m₁ : ℝ) - 7) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (m₁.choose j₁ : ℝ) :=
      hK1_lb.trans (mul_le_mul_of_nonneg_right (hm1_le_n.trans (le_self_pow₀ hn1_ge1 (by norm_num))) (Nat.cast_nonneg _))
    rw [div_le_iff₀ hK1_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 - rc.Hlo * (m₁ : ℝ)))
    rw [← rpow_add (by norm_num), show rc.Hlo * (m₁ : ℝ) - 7 + (7 - rc.Hlo * (m₁ : ℝ)) = 0 by ring, rpow_zero] at hmul
    linarith
  have hinv2 : 1 / (m₂.choose j₂ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - rc.Hlo * (m₂ : ℝ)) := by
    have hK2_lb := choose_near_modal_ge_rpow rc hrc m₂ j₂ (by clear * - hn hm_eq hm1 hm1hi hm2_eq; omega) hj2 hnear2
    have h1 : (2 : ℝ) ^ (rc.Hlo * (m₂ : ℝ) - 7) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (m₂.choose j₂ : ℝ) :=
      hK2_lb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm2_le_n 3) (Nat.cast_nonneg _))
    rw [div_le_iff₀ hK2_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 - rc.Hlo * (m₂ : ℝ)))
    rw [← rpow_add (by norm_num), show rc.Hlo * (m₂ : ℝ) - 7 + (7 - rc.Hlo * (m₂ : ℝ)) = 0 by ring, rpow_zero] at hmul
    linarith
  have hCk_le_2m : (m.choose k : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow m k
  set dk := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have hCk_gam := choose_mul_r_pow_gamma_le rc hrc n k hact
  have hf_eq : (f : ℝ) = (n : ℝ) - 3 * (m : ℝ) := by
    have := Nat.cast_sub (R := ℝ) (show 3 * m ≤ n by clear * - hm_eq; omega); push_cast at this; exact this
  have hm2_R : (m₂ : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm1
  have he2_R : (e₂ : ℝ) = (f : ℝ) - (e₁ : ℝ) := Nat.cast_sub he1_le_f
  have hj1_R : (j₁ : ℝ) ≤ rc.ρ * (m₁ : ℝ) + 1 := by
    unfold RegCert.ρ; rw [hj1_eq]
    have h1 := Nat.cast_div_le (α := ℝ) (m := (m₁ + 1) * rc.ρNum) (n := 1000000)
    have h2 : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
    push_cast at h1; linarith
  have hj2_R : (j₂ : ℝ) ≤ rc.ρ * (m₂ : ℝ) + 3 := by
    unfold RegCert.ρ
    have h1 : (j₂ : ℤ) ≤ (((m₂ + 1) * rc.ρNum / 1000000 : ℕ) : ℤ) + 2 := by
      generalize (m₂ + 1) * rc.ρNum / 1000000 = j2s at hnear2 ⊢
      clear * - hnear2; omega
    have h2 : (j₂ : ℝ) ≤ (((m₂ + 1) * rc.ρNum / 1000000 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
    have h3 := Nat.cast_div_le (α := ℝ) (m := (m₂ + 1) * rc.ρNum) (n := 1000000)
    have h4 : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
    push_cast at h3; linarith
  have h12ρ_pos : (0 : ℝ) < 1 - 2 * rc.ρ := by
    unfold RegCert.ρ
    have hρ' : (rc.ρNum : ℝ) ≤ 45000 := by exact_mod_cast hs.hρ_hi
    linarith only [hρ']
  have hdev_m1R : (1 - 2 * rc.ρ) * (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) ≤ (dk : ℝ) + (1 - 2 * rc.ρ) := by
    have hR : ((1000000 - 2 * rc.ρNum : ℕ) : ℝ) * (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) ≤
        1000000 * (dk : ℝ) + ((1000000 - 2 * rc.ρNum : ℕ) : ℝ) := by exact_mod_cast hdev_m1
    rw [Nat.cast_sub (by have := hs.hρ_hi; omega)] at hR; push_cast at hR
    unfold RegCert.ρ; linarith
  have hm_loR : μR3 * (n : ℝ) - 1 ≤ (m : ℝ) := by
    unfold μR3
    have hlt := Nat.lt_div_mul_add (a := 32879 * n) (show 0 < 100000 by norm_num)
    have hR : ((32879 * n : ℕ) : ℝ) < (m : ℝ) * 100000 + 100000 := by exact_mod_cast hlt
    push_cast at hR; linarith
  have hm_hiR : (m : ℝ) ≤ μR3 * (n : ℝ) := by
    unfold μR3; rw [hm_eq]
    have := Nat.cast_div_le (α := ℝ) (m := 32879 * n) (n := 100000)
    push_cast at this; linarith
  have hdHi_R : ((rc.dHiNum * n / 1000000 : ℕ) : ℝ) ≤ rc.dHi * (n : ℝ) := by
    unfold RegCert.dHi
    have := Nat.cast_div_le (α := ℝ) (m := rc.dHiNum * n) (n := 1000000)
    push_cast at this; linarith
  have hm1_abs : |(m₁ : ℝ) - (m : ℝ) / 2| ≤ 16 / 100 * (m : ℝ) + 1 := by
    have hlo' : ((34 * m / 100 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm1lo
    have hhi' : (m₁ : ℝ) ≤ ((66 * m / 100 : ℕ) : ℝ) := by exact_mod_cast hm1hi
    have h1' := Nat.lt_div_mul_add (a := 34 * m) (show 0 < 100 by norm_num)
    have h1R : ((34 * m : ℕ) : ℝ) < ((34 * m / 100 : ℕ) : ℝ) * 100 + 100 := by exact_mod_cast h1'
    have h2' := Nat.cast_div_le (α := ℝ) (m := 66 * m) (n := 100)
    push_cast at h1R h2'
    rw [abs_le]; constructor <;> linarith
  have hB0_err_le : |1 - rc.Hlo - rc.ρ - rc.B0| ≤ 4 := by
    have hρ0 : (0 : ℝ) ≤ rc.ρ := by unfold RegCert.ρ; positivity
    have hHlo_le1 : rc.Hlo - rc.ρ ≤ 1 := by linarith only [hs.hHlo_lt1, hρ0]
    have h1 := hs.hInt
    unfold μR3 at h1
    nlinarith only [h1, hHlo_le1]
  have hInt_diff : (1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) ≤
      |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100) * μR3 * (n : ℝ) + 4 := by
    have ha0 : (0 : ℝ) ≤ |1 - rc.Hlo - rc.ρ - rc.B0| := abs_nonneg _
    have h1 : (1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * |(m₁ : ℝ) - (m : ℝ) / 2| := by
      calc _ ≤ |(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2)| := le_abs_self _
        _ = _ := abs_mul _ _
    have h2 : |1 - rc.Hlo - rc.ρ - rc.B0| * |(m₁ : ℝ) - (m : ℝ) / 2| ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hm1_abs ha0
    have h3 : |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (m : ℝ)) ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (μR3 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm_hiR]) ha0
    linarith only [h1, h2, h3, hB0_err_le]
  have hInt_diff2 : -(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) ≤
      |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100) * μR3 * (n : ℝ) + 4 := by
    have ha0 : (0 : ℝ) ≤ |1 - rc.Hlo - rc.ρ - rc.B0| := abs_nonneg _
    have h1 : -(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * |(m₁ : ℝ) - (m : ℝ) / 2| := by
      calc _ ≤ |-(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2)| := le_abs_self _
        _ = |-(1 - rc.Hlo - rc.ρ - rc.B0)| * |(m₁ : ℝ) - (m : ℝ) / 2| := abs_mul _ _
        _ = _ := by rw [abs_neg]
    have h2 : |1 - rc.Hlo - rc.ρ - rc.B0| * |(m₁ : ℝ) - (m : ℝ) / 2| ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hm1_abs ha0
    have h3 : |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (m : ℝ)) ≤
        |1 - rc.Hlo - rc.ρ - rc.B0| * (16 / 100 * (μR3 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm_hiR]) ha0
    linarith only [h1, h2, h3, hB0_err_le]
  have hSlope_step : (1 - rc.Hlo - rc.ρ) * ((Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) / 2) ≤
      rc.gam * rc.lgRlo * (dk : ℝ) + 1 := by
    have hpos_C : 0 < 1 - rc.Hlo - rc.ρ := by linarith only [hs.hHlo_lt1]
    have hC_le1 : 1 - rc.Hlo - rc.ρ ≤ 1 := by
      have hH0 : (0 : ℝ) ≤ rc.Hlo := by unfold RegCert.Hlo; positivity
      have hρ0 : (0 : ℝ) ≤ rc.ρ := by unfold RegCert.ρ; positivity
      linarith only [hH0, hρ0]
    have h1 : (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) / 2 ≤ (dk : ℝ) / (2 * (1 - 2 * rc.ρ)) + 1 / 2 := by
      have h2 := div_le_div_of_nonneg_right hdev_m1R (show (0 : ℝ) ≤ 2 * (1 - 2 * rc.ρ) by linarith only [h12ρ_pos])
      have hL : (1 - 2 * rc.ρ) * (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) / (2 * (1 - 2 * rc.ρ)) =
          (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) / 2 := by field_simp [h12ρ_pos.ne']
      have hR : ((dk : ℝ) + (1 - 2 * rc.ρ)) / (2 * (1 - 2 * rc.ρ)) = (dk : ℝ) / (2 * (1 - 2 * rc.ρ)) + 1 / 2 := by
        field_simp [h12ρ_pos.ne']
      linarith only [h2, hL, hR]
    have h2 : (1 - rc.Hlo - rc.ρ) / (2 * (1 - 2 * rc.ρ)) ≤ rc.gam * rc.lgRlo := by
      rw [div_le_iff₀ (by linarith only [h12ρ_pos] : (0 : ℝ) < 2 * (1 - 2 * rc.ρ))]
      linarith only [hs.hGam_slope]
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg dk)
    calc (1 - rc.Hlo - rc.ρ) * ((Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) / 2)
        ≤ (1 - rc.Hlo - rc.ρ) * ((dk : ℝ) / (2 * (1 - 2 * rc.ρ)) + 1 / 2) :=
          mul_le_mul_of_nonneg_left h1 hpos_C.le
      _ = ((1 - rc.Hlo - rc.ρ) / (2 * (1 - 2 * rc.ρ))) * (dk : ℝ) + (1 - rc.Hlo - rc.ρ) / 2 := by ring
      _ ≤ (rc.gam * rc.lgRlo) * (dk : ℝ) + 1 := by linarith only [h3, hC_le1]
  have h1_le_n6 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ hn1_ge1
  have hClip_coeff_nn : (0 : ℝ) ≤ (3 - rc.Hlo + rc.ρ) / 2 + rc.gam * rc.lgRmixHi := by
    have hρ0 : (0 : ℝ) ≤ rc.ρ := by unfold RegCert.ρ; positivity
    have h1 : 0 ≤ 3 - rc.Hlo + rc.ρ := by linarith only [hs.hHlo_lt1, hρ0]
    have h2 : 0 ≤ rc.gam * rc.lgRmixHi :=
      mul_nonneg (le_trans (by norm_num) hs.hgam_lo) (by unfold RegCert.lgRmixHi; positivity)
    linarith only [h1, h2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hInt_n := mul_le_mul_of_nonneg_right hs.hInt hn0
  have hClip_n := mul_le_mul_of_nonneg_right hs.hClip hn0
  have hm_term : -(rc.Hlo - rc.ρ) / 2 * (m : ℝ) ≤ -(rc.Hlo - rc.ρ) / 2 * (μR3 * (n : ℝ)) + 1 := by
    have hHlo_ρ_pos : 0 < rc.Hlo - rc.ρ := sub_pos.mpr hs.hHlo_gt_ρ
    have hρ0 : (0 : ℝ) ≤ rc.ρ := by unfold RegCert.ρ; positivity
    have hHlo_ρ_le1 : rc.Hlo - rc.ρ ≤ 1 := by linarith only [hs.hHlo_lt1, hρ0]
    nlinarith only [hm_loR, hHlo_ρ_pos, hHlo_ρ_le1]
  have hm_clip := mul_le_mul_of_nonneg_left hm_hiR hClip_coeff_nn
  have hd_clip := mul_le_mul_of_nonneg_left hdHi_R (sub_nonneg.mpr hs.hgam_lo)
  constructor
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hinv1 (by positivity)).trans ?_
    have hre : (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) * (((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - rc.Hlo * (m₁ : ℝ))) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * ((m.choose k : ℝ) * (2 : ℝ) ^ (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ)))) := by
      rw [rpow_add (by norm_num), rpow_natCast]; ring
    have htg : (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30)) := by
      rw [rpow_add (by norm_num)]; ring
    rw [hre, htg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases he1_cases with ⟨he1_ub, _⟩ | ⟨he1_0, hge, _⟩ | ⟨he1_f, _, hsh_ge⟩
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      calc (2 : ℝ) ^ ((m : ℝ) + (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))))
          = 1 * (2 : ℝ) ^ ((m : ℝ) + (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ)))) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30) := by
          refine mul_le_mul h1_le_n6 (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
          push_cast; rw [hm2_R] at hj2_R
          have hid : (m : ℝ) + ((e₁ : ℝ) + (m₁ : ℝ) + (j₂ : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))) =
              ((e₁ : ℝ) - ((f : ℝ) / 2 - rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2))) +
              ((j₂ : ℝ) - rc.ρ * ((m : ℝ) - (m₁ : ℝ))) +
              (1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) +
              (n : ℝ) / 2 + (-(rc.Hlo - rc.ρ) / 2 * (m : ℝ)) + 7 := by rw [hf_eq]; ring
          linarith only [hid, he1_ub, hj2_R, hInt_diff, hm_term, hInt_n]
    · -- Clipped Left (`e₁ = 0`, `2 * m₁ ≥ m`): apply `choose_mul_r_pow_gamma_le`!
      have habs_m1 : (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) = 2 * (m₁ : ℝ) - (m : ℝ) := by
        have : Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) = 2 * m₁ - m := by clear * - hge; omega
        rw [this]; have := Nat.cast_sub (R := ℝ) (show m ≤ 2 * m₁ by clear * - hge; omega); push_cast at this; exact this
      rw [habs_m1] at hSlope_step
      have hexp_le : (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))) ≤
          rc.gam * rc.lgRlo * (dk : ℝ) + ((1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 11) := by
        rw [he1_0]; push_cast; rw [hm2_R] at hj2_R
        have hid : (m₁ : ℝ) + (rc.ρ * ((m : ℝ) - (m₁ : ℝ)) + 3) + (7 - rc.Hlo * (m₁ : ℝ)) =
            (1 - rc.Hlo - rc.ρ) * ((2 * (m₁ : ℝ) - (m : ℝ)) / 2) + (1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 10 := by ring
        linarith only [hj2_R, hSlope_step, hid]
      have h1 : (m.choose k : ℝ) * (2 : ℝ) ^ (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))) ≤
          ((m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ))) *
            (2 : ℝ) ^ ((1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 11) := by
        rw [mul_assoc, ← rpow_add (by norm_num)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (Nat.cast_nonneg _)
      refine h1.trans ((mul_le_mul_of_nonneg_right hCk_gam (by positivity)).trans ?_)
      rw [mul_assoc, ← rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
      linarith only [hm_clip, hd_clip, hClip_n]
    · -- `e₁ = f` on Left side: interior inequality `f ≤ f/2 + B0*(m/2 - m₁) + 2` holds directly!
      refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      calc (2 : ℝ) ^ ((m : ℝ) + (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))))
          = 1 * (2 : ℝ) ^ ((m : ℝ) + (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - rc.Hlo * (m₁ : ℝ)))) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30) := by
          refine mul_le_mul h1_le_n6 (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
          rw [he1_f]; push_cast; rw [hm2_R] at hj2_R
          have hid : (m : ℝ) + ((f : ℝ) + (m₁ : ℝ) + (j₂ : ℝ) + (7 - rc.Hlo * (m₁ : ℝ))) =
              ((f : ℝ) - ((f : ℝ) / 2 - rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2))) +
              ((j₂ : ℝ) - rc.ρ * ((m : ℝ) - (m₁ : ℝ))) +
              (1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2) +
              (n : ℝ) / 2 + (-(rc.Hlo - rc.ρ) / 2 * (m : ℝ)) + 7 := by rw [hf_eq]; ring
          linarith only [hid, hsh_ge, hj2_R, hInt_diff, hm_term, hInt_n]
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hinv2 (by positivity)).trans ?_
    have hre : (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) * (((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - rc.Hlo * (m₂ : ℝ))) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * ((m.choose k : ℝ) * (2 : ℝ) ^ (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ)))) := by
      rw [rpow_add (by norm_num), rpow_natCast]; ring
    have htg : (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30)) := by
      rw [rpow_add (by norm_num)]; ring
    rw [hre, htg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases he1_cases with ⟨_, he2_ub⟩ | ⟨he1_0, _, hsh_ge⟩ | ⟨he1_f, hlt, _⟩
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      calc (2 : ℝ) ^ ((m : ℝ) + (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ))))
          = 1 * (2 : ℝ) ^ ((m : ℝ) + (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ)))) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30) := by
          refine mul_le_mul h1_le_n6 (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
          push_cast; rw [hm2_R]
          have hid : (m : ℝ) + ((e₂ : ℝ) + ((m : ℝ) - (m₁ : ℝ)) + (j₁ : ℝ) + (7 - rc.Hlo * ((m : ℝ) - (m₁ : ℝ)))) =
              ((e₂ : ℝ) - ((f : ℝ) / 2 + rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2))) +
              ((j₁ : ℝ) - rc.ρ * (m₁ : ℝ)) +
              (-(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2)) +
              (n : ℝ) / 2 + (-(rc.Hlo - rc.ρ) / 2 * (m : ℝ)) + 7 := by rw [hf_eq]; ring
          linarith only [hid, he2_ub, hj1_R, hInt_diff2, hm_term, hInt_n]
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      calc (2 : ℝ) ^ ((m : ℝ) + (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ))))
          = 1 * (2 : ℝ) ^ ((m : ℝ) + (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ)))) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823595 / 10000000 : ℝ) * (n : ℝ) + 30) := by
          refine mul_le_mul h1_le_n6 (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
          push_cast; rw [he2_R, he1_0]; push_cast; rw [hm2_R]
          have hid : (m : ℝ) + (((f : ℝ) - 0) + ((m : ℝ) - (m₁ : ℝ)) + (j₁ : ℝ) + (7 - rc.Hlo * ((m : ℝ) - (m₁ : ℝ)))) =
              ((f : ℝ) - ((f : ℝ) / 2 + rc.B0 * ((m₁ : ℝ) - (m : ℝ) / 2))) +
              ((j₁ : ℝ) - rc.ρ * (m₁ : ℝ)) +
              (-(1 - rc.Hlo - rc.ρ - rc.B0) * ((m₁ : ℝ) - (m : ℝ) / 2)) +
              (n : ℝ) / 2 + (-(rc.Hlo - rc.ρ) / 2 * (m : ℝ)) + 7 := by rw [hf_eq]; ring
          linarith only [hid, hsh_ge, hj1_R, hInt_diff2, hm_term, hInt_n]
    · -- Clipped Right (`e₁ = f`, `e₂ = 0`, `2 * m₁ < m`): apply `choose_mul_r_pow_gamma_le`!
      have habs_m1 : (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) = (m : ℝ) - 2 * (m₁ : ℝ) := by
        have : Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) = m - 2 * m₁ := by clear * - hlt; omega
        rw [this]; have := Nat.cast_sub (R := ℝ) (show 2 * m₁ ≤ m by clear * - hlt; omega); push_cast at this; exact this
      rw [habs_m1] at hSlope_step
      have hexp_le : (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ))) ≤
          rc.gam * rc.lgRlo * (dk : ℝ) + ((1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 11) := by
        push_cast; rw [he2_R, he1_f, sub_self, hm2_R]
        have hid : 0 + ((m : ℝ) - (m₁ : ℝ)) + (rc.ρ * (m₁ : ℝ) + 1) + (7 - rc.Hlo * ((m : ℝ) - (m₁ : ℝ))) =
            (1 - rc.Hlo - rc.ρ) * (((m : ℝ) - 2 * (m₁ : ℝ)) / 2) + (1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 8 := by ring
        linarith only [hj1_R, hSlope_step, hid]
      have h1 : (m.choose k : ℝ) * (2 : ℝ) ^ (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - rc.Hlo * (m₂ : ℝ))) ≤
          ((m.choose k : ℝ) * (2 : ℝ) ^ (rc.gam * rc.lgRlo * (dk : ℝ))) *
            (2 : ℝ) ^ ((1 - rc.Hlo + rc.ρ) / 2 * (m : ℝ) + 11) := by
        rw [mul_assoc, ← rpow_add (by norm_num)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (Nat.cast_nonneg _)
      refine h1.trans ((mul_le_mul_of_nonneg_right hCk_gam (by positivity)).trans ?_)
      rw [mul_assoc, ← rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
      linarith only [hm_clip, hd_clip, hClip_n]

/-! ## Concrete `Small` decay of all four Liu §5 R4A error terms (Uniform Across All 14 Regimes!) -/

noncomputable def BmaxR3 (n : ℕ) : ℝ := 32 * (n : ℝ) * (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ))

noncomputable def U_badP_R3 (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ ((20 / 100 : ℝ) * (n : ℝ)) * BmaxR3 n *
    (2 : ℝ) ^ (-(52323388 / 100000000 : ℝ) * (n : ℝ))

noncomputable def U_miss_R3 (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

noncomputable def U_ret_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (50 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 12 * (2 : ℝ) ^ ((4823595 / 10000000 - 4823597 / 10000000 : ℝ) * (n : ℝ))

noncomputable def U_pair_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 4 * BmaxR3 n *
    (2 : ℝ) ^ ((4823595 / 10000000 - 4823597 / 10000000 : ℝ) * (n : ℝ))

noncomputable def UES_R3 (n : ℕ) : ℝ := U_badP_R3 n + U_miss_R3 n + U_ret_R3 n + U_pair_R3 n

theorem small_UES_R3 : Small (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ) * UES_R3 n) := by
  have bN1 : Bd (fun n => ((n + 1 : ℕ) : ℝ)) 2 1 0 := by
    refine bd_of 2 1 0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    simp only [pow_one, zero_mul, rpow_zero, mul_one]; push_cast; linarith
  have bB : Bd BmaxR3 32 1 (1 / 2 ^ 23) := by
    refine bd_of 32 1 (1 / 2 ^ 23) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold BmaxR3; positivity, ?_⟩
    unfold BmaxR3; simp [pow_one]
  have b_badP : Bd U_badP_R3 (2 * 2 ^ 60 * 32) 2 (20 / 100 + 1 / 2 ^ 23 + -(52323388 / 100000000)) := by
    have h := (((bN1.mul (bd_const ((2 : ℝ) ^ (60 : ℝ)) (by positivity))).mul
      (bd_exp (20 / 100))).mul bB).mul (bd_exp (-(52323388 / 100000000)))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_badP_R3 BmaxR3; positivity, le_of_eq ?_⟩
    unfold U_badP_R3; push_cast; ring
  have b_miss : Bd U_miss_R3 1 0 (-1) := by
    refine bd_of 1 0 (-1) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_miss_R3; positivity, le_of_eq ?_⟩
    unfold U_miss_R3; simp
  have bN3 : Bd (fun n => ((n + 1 : ℕ) : ℝ) ^ 3) (2 ^ 3) 3 0 := by
    have h := bN1.mul (bN1.mul bN1)
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ⟨by positivity, le_of_eq (by ring)⟩
  have bN6 : Bd (fun n => ((n + 1 : ℕ) : ℝ) ^ 6) (2 ^ 6) 6 0 := by
    have h := bN3.mul bN3
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ⟨by positivity, le_of_eq (by ring)⟩
  have bN12 : Bd (fun n => ((n + 1 : ℕ) : ℝ) ^ 12) (2 ^ 12) 12 0 := by
    have h := bN6.mul bN6
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ⟨by positivity, le_of_eq (by ring)⟩
  have b_ret : Bd U_ret_R3 (2 ^ 50 * 2 ^ 12) 12 (4823595 / 10000000 - 4823597 / 10000000) := by
    have h := ((bd_const ((2 : ℝ) ^ (50 : ℝ)) (by positivity)).mul bN12).mul
      (bd_exp (4823595 / 10000000 - 4823597 / 10000000))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_ret_R3; positivity, le_of_eq ?_⟩
    unfold U_ret_R3; ring
  have b_pair : Bd U_pair_R3 (2 ^ 20 * 2 ^ 4 * 32) 5
      (1 / 2 ^ 23 + (4823595 / 10000000 - 4823597 / 10000000)) := by
    have h := (((bd_const ((2 : ℝ) ^ (20 : ℝ)) (by positivity)).mul
      (bN1.mul (bN1.mul (bN1.mul bN1)))).mul bB).mul
      (bd_exp (4823595 / 10000000 - 4823597 / 10000000))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_pair_R3 BmaxR3; positivity, le_of_eq ?_⟩
    unfold U_pair_R3; ring
  have b_tot := ((b_badP.add b_miss).add b_ret).add b_pair
  have b_pref : Bd (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ)) 31 2 0 := by
    refine bd_of 31 2 0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    simp only [zero_mul, rpow_zero, mul_one]; push_cast; nlinarith
  have b_all := b_pref.mul b_tot
  refine b_all.small ?_
  norm_num

end SS.Fast.Liu5

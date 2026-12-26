import Submission.Fast.Liu5.Params
import Submission.Fast.Liu5.Cost
import Submission.Fast.Liu5.Coverage
import Submission.Fast.Harmonic.Cert
import Submission.Fast.Numbers.Asym

/-!
# Quantitative Rate Certificate for `LM08-R5` (`48235089 / 100000000 = 0.48235089`)

Zero-regime, zero-kink, `dp`-balanced asymmetric `(j₁ ≠ j₂, m₁)` join at `μ = 1/3`
(`m = n / 3`, `f = n - 3m ∈ {0, 1, 2}`, `e₁ = 0`):
1. Exact binary-entropy bounds `choose_le_binEnt` and `binom_max_ge_binEnt` (zero Stirling).
2. Quadratic entropy gap `one_sub_binEnt_ge_quad`: `1 - h₂(1/2 - t) ≥ (2 / ln 2) * t²`.
3. Active-layer deviation `activeLayerR5_dev`: `100 * |m - 2k| ≤ 28 * m` (so `dp ≤ 0.14`).
4. Active-layer geometry & `K` bounds (`activeLayerR5_params`, `activeLayerR5_K_bounds`).
5. Global strict concavity of both Left and Right rate curves on `[0, 0.14]` via exact
   degree-5 Bernstein positivity certificates (`rateL_le_target`, `rateR_le_target`).
6. Uniform retained-list bounds (`activeLayerR5_retained_core`) using `k ↔ m - k` symmetry.
7. `Small` decay of all four Liu §5 error components at `capR3 n = 2^(48235092 * n / 10^8 + 1)`
   and `BmaxR3 n = 32 * n * 2^((1 / 2^28) * n)`.
-/

open Finset Real Filter SS.Fast.Harmonic SS.Fast.Numbers

namespace SS.Fast.Liu5

/-! ## 1. Global `LM08-R5` Bit-Width, Cap, and Active-Layer Predicates -/

/-- Prime bit-width `L0R3 n = ⌊ηR3 * n⌋ + 1` (`ηR3 = 523223092 / 10^9`). -/
def L0R3 (n : ℕ) : ℕ := 523223092 * n / 1000000000 + 1

/-- Liu §5 online cap `capR3 n = 2^(⌊TR3 * n⌋ + 1)` (`TR3 = 48235092 / 10^8`). -/
def capR3 (n : ℕ) : ℕ := 2 ^ (482350889 * n / 1000000000 + 1)

/-- Maximum bad-prime weight `sR4 m = 2 * ⌊m / 10⌋ + 8`. -/
def sR4 (m : ℕ) : ℕ := 2 * (m / 10) + 8

/-- Active-layer predicate: `k ≤ m` and `2^(m - 18 n / 1000) ≤ (m + 1) * C(m, k)`. -/
def activeLayerR5 (n k : ℕ) : Prop :=
  let m := mBlockR4 n
  k ≤ m ∧ 2 ^ (m - 18 * n / 1000) ≤ (m + 1) * m.choose k

/-! ## 2. Exact Binomial ↔ Binary-Entropy Bounds (Zero Stirling) -/

theorem two_rpow_mul_nat (x : ℝ) (k : ℕ) : (2 : ℝ) ^ (x * (k : ℝ)) = ((2 : ℝ) ^ x) ^ k := by
  rw [rpow_mul (by norm_num), rpow_natCast]

theorem binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt; rw [show 1 - (1 - x) = x by ring]; ring

theorem binEnt_half : binEnt (1 / 2) = 1 := by
  unfold binEnt
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x := by
  unfold binEnt
  have hp : x * Real.logb 2 x ≤ 0 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.logb_nonpos (by norm_num) h0 h1)
  have hq : (1 - x) * Real.logb 2 (1 - x) ≤ 0 := by
    by_cases hx : x = 1
    · simp [hx]
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.logb_nonpos (by norm_num) (by linarith) (by linarith))
  linarith

/-- For any `j ≤ N` and `p ∈ (0, 1)`, `C(N, j) ≤ p^{-j} (1 - p)^{-(N - j)}`. -/
theorem choose_le_inv_binom (N j : ℕ) (hj : j ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) ≤ 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have hsum := add_pow p (1 - p) N
  rw [show p + (1 - p) = 1 by ring, one_pow] at hsum
  have hle := single_le_sum (s := range (N + 1))
    (f := fun k => p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ))
    (fun k _ => by positivity) (mem_range.mpr (by omega : j < N + 1))
  linarith [show (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) =
    p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) by ring]

/-- Upper bound `C(N, j) ≤ 2^{N * binEnt (j / N)}` for `0 < j < N`. -/
theorem choose_le_binEnt (N j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    (N.choose j : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEnt ((j : ℝ) / (N : ℝ))) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set p : ℝ := (j : ℝ) / (N : ℝ)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hj0) hNR
  have hp1 : p < 1 := (div_lt_one hNR).mpr (by exact_mod_cast hjN)
  have hq0 : 0 < 1 - p := by linarith
  have h1 := choose_le_inv_binom N j hjN.le hp0 hp1
  have hpow : p ^ j * (1 - p) ^ (N - j) = (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by
    have hp_eq : p ^ j = (2 : ℝ) ^ (Real.logb 2 p * (j : ℝ)) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hp0]
      rw [← Real.rpow_natCast, ← rpow_mul (by norm_num)]
    have hq_eq : (1 - p) ^ (N - j) = (2 : ℝ) ^ (Real.logb 2 (1 - p) * ((N - j : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq0]
      rw [← Real.rpow_natCast, ← rpow_mul (by norm_num)]
    rw [hp_eq, hq_eq, ← rpow_add (by norm_num)]
    congr 1
    have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
    have hjp : (j : ℝ) = (N : ℝ) * p := by dsimp only [p]; field_simp [hNR.ne']
    rw [hsub, hjp]; unfold binEnt; ring
  rw [mul_assoc, hpow] at h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by positivity
  calc (N.choose j : ℝ) ≤ 1 / (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := (le_div_iff₀ hpos).mpr h1
    _ = (2 : ℝ) ^ ((N : ℝ) * binEnt p) := by
      rw [show -(N : ℝ) * binEnt p = -((N : ℝ) * binEnt p) by ring, rpow_neg (by norm_num), one_div, inv_inv]

/-- Lower bound `2^{N * binEnt (j / N)} ≤ (N + 1) * C(N, j)` for `0 < j < N`. -/
theorem binom_ge_binEnt (N j : ℕ) (hj0 : 0 < j) (hjN : j < N) :
    (2 : ℝ) ^ ((N : ℝ) * binEnt ((j : ℝ) / (N : ℝ))) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set p : ℝ := (j : ℝ) / (N : ℝ)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hj0) hNR
  have hp1 : p < 1 := (div_lt_one hNR).mpr (by exact_mod_cast hjN)
  have hq0 : 0 < 1 - p := by linarith
  have hlo : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * p := by
    dsimp only [p]; push_cast; field_simp [hNR.ne']; nlinarith
  have hhi : ((N + 1 : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) := by
    dsimp only [p]; push_cast; field_simp [hNR.ne']
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN.le
    nlinarith
  have hmax := binom_max_term_ge N j hjN.le hp0 hp1 hlo hhi
  have hpow : p ^ j * (1 - p) ^ (N - j) = (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by
    have hp_eq : p ^ j = (2 : ℝ) ^ (Real.logb 2 p * (j : ℝ)) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hp0]
      rw [← Real.rpow_natCast, ← rpow_mul (by norm_num)]
    have hq_eq : (1 - p) ^ (N - j) = (2 : ℝ) ^ (Real.logb 2 (1 - p) * ((N - j : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq0]
      rw [← Real.rpow_natCast, ← rpow_mul (by norm_num)]
    rw [hp_eq, hq_eq, ← rpow_add (by norm_num)]
    congr 1
    have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
    have hjp : (j : ℝ) = (N : ℝ) * p := by dsimp only [p]; field_simp [hNR.ne']
    rw [hsub, hjp]; unfold binEnt; ring
  have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by
    rw [← hpow]; linarith only [hmax]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by positivity
  calc (2 : ℝ) ^ ((N : ℝ) * binEnt p)
      = 1 / (2 : ℝ) ^ (-(N : ℝ) * binEnt p) := by
        rw [show -(N : ℝ) * binEnt p = -((N : ℝ) * binEnt p) by ring, rpow_neg (by norm_num), one_div, inv_inv]
    _ ≤ ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) := (div_le_iff₀ hpos).mpr h1

/-- Quadratic lower bound `1 - h₂(1/2 - t) ≥ (2 / ln 2) * t²` for `0 ≤ t < 1/2`. -/
theorem one_sub_binEnt_ge_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (2 / Real.log 2) * t ^ 2 ≤ 1 - binEnt (1 / 2 - t) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ → ℝ := fun u => (1 / 2 - u) * Real.log (1 - 2 * u) + (1 / 2 + u) * Real.log (1 + 2 * u) - 2 * u ^ 2
  let gp : ℝ → ℝ := fun u => Real.log (1 + 2 * u) - Real.log (1 - 2 * u) - 4 * u
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (gp u) u := by
    intro u hu
    have hm : 0 < 1 - 2 * u := by linarith [hu.2]
    have hp : 0 < 1 + 2 * u := by linarith [hu.1]
    have d1 : HasDerivAt (fun x => 1 / 2 - x) (-1) u := by
      have h := (hasDerivAt_id' u).const_sub (1 / 2 : ℝ); exact h
    have d2 : HasDerivAt (fun x => Real.log (1 - 2 * x)) (-2 / (1 - 2 * u)) u := by
      have h : HasDerivAt (fun x => 1 - 2 * x) (-2) u := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 : ℝ)
        exact h1.const_sub 1
      exact h.log hm.ne'
    have d3 : HasDerivAt (fun x => 1 / 2 + x) 1 u := (hasDerivAt_id' u).const_add (1 / 2 : ℝ)
    have d4 : HasDerivAt (fun x => Real.log (1 + 2 * x)) (2 / (1 + 2 * u)) u := by
      have h : HasDerivAt (fun x => 1 + 2 * x) 2 u := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 : ℝ)
        exact h1.const_add 1
      exact h.log hp.ne'
    have d5 : HasDerivAt (fun x => 2 * x ^ 2) (4 * u) u := by
      have h := (hasDerivAt_pow 2 u).const_mul (2 : ℝ)
      convert h using 1; ring
    have hd : HasDerivAt g (((-1) * Real.log (1 - 2 * u) + (1 / 2 - u) * (-2 / (1 - 2 * u))) +
        (1 * Real.log (1 + 2 * u) + (1 / 2 + u) * (2 / (1 + 2 * u))) - 4 * u) u :=
      ((d1.mul d2).add (d3.mul d4)).sub d5
    refine hd.congr_deriv ?_
    dsimp only [gp]; field_simp [hm.ne', hp.ne']; ring
  have hgp_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt gp (16 * u ^ 2 / (1 - 4 * u ^ 2)) u := by
    intro u hu
    have hm : 0 < 1 - 2 * u := by linarith [hu.2]
    have hp : 0 < 1 + 2 * u := by linarith [hu.1]
    have d1 : HasDerivAt (fun x => Real.log (1 + 2 * x)) (2 / (1 + 2 * u)) u := by
      have h : HasDerivAt (fun x => 1 + 2 * x) 2 u := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 : ℝ)
        exact h1.const_add 1
      exact h.log hp.ne'
    have d2 : HasDerivAt (fun x => Real.log (1 - 2 * x)) (-2 / (1 - 2 * u)) u := by
      have h : HasDerivAt (fun x => 1 - 2 * x) (-2) u := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 : ℝ)
        exact h1.const_sub 1
      exact h.log hm.ne'
    have d3 : HasDerivAt (fun x => 4 * x) 4 u := by
      have h1 := (hasDerivAt_id' u).const_mul (4 : ℝ); rwa [mul_one] at h1
    have hd : HasDerivAt gp (2 / (1 + 2 * u) - (-2 / (1 - 2 * u)) - 4) u := (d1.sub d2).sub d3
    convert hd using 1
    rw [show 1 - 4 * u ^ 2 = (1 - 2 * u) * (1 + 2 * u) by ring]
    have hm' : 1 - u * 2 ≠ 0 := by linarith
    have hp' : 1 + u * 2 ≠ 0 := by linarith
    field_simp [hm.ne', hp.ne', hm', hp']; ring
  have hgp_mono : MonotoneOn gp (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hgp_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hgp_deriv u (by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hcc : u ∈ Set.Icc 0 t := by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu
      rw [(hgp_deriv u hcc).deriv]
      have hden : 0 < 1 - 4 * u ^ 2 := by nlinarith [hcc.1, hcc.2]
      exact div_nonneg (by positivity) hden.le
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hcc : u ∈ Set.Icc 0 t := by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu
      rw [(hg_deriv u hcc).deriv]
      have h0 : gp 0 = 0 := by simp [gp]
      rw [← h0]; exact hgp_mono (Set.left_mem_Icc.mpr ht0) hcc hcc.1
  have hg_nn : 0 ≤ g t := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]; exact hg_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hid : 1 - binEnt (1 / 2 - t) =
      ((1 / 2 - t) * Real.log (1 - 2 * t) + (1 / 2 + t) * Real.log (1 + 2 * t)) / Real.log 2 := by
    unfold binEnt Real.logb
    have hm : 0 < 1 - 2 * t := by linarith
    have hp : 0 < 1 + 2 * t := by linarith
    rw [show (1 / 2 - t : ℝ) = (1 - 2 * t) / 2 by ring,
      show (1 - (1 - 2 * t) / 2 : ℝ) = (1 + 2 * t) / 2 by ring,
      Real.log_div hm.ne' (by norm_num), Real.log_div hp.ne' (by norm_num)]
    field_simp [hlog2.ne']; ring
  rw [hid, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by dsimp only [g] at hg_nn; linarith) hlog2.le

/-- `C(m, k) ≤ 2^{m * (1 - 2 t² / ln 2)}` where `t = |m - 2k| / (2m)`. -/
theorem choose_le_quad_binEnt (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) :
    let t : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
    (m.choose k : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - (2 / Real.log 2) * t ^ 2)) := by
  intro t
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hk0 : k = 0
  · subst hk0
    have hlog2 : Real.log 2 > 0.69 := by have h := log2_bounds.1; norm_num at h ⊢; linarith
    have ht : t = 1 / 2 := by dsimp only [t]; unfold absDiff2; simp; field_simp [hmR.ne']
    rw [ht, Nat.choose_zero_right, Nat.cast_one]
    have : (1 - (2 / Real.log 2) * (1 / 2) ^ 2) * (m : ℝ) ≥ 0 := by
      have : 2 / Real.log 2 * (1 / 2 : ℝ) ^ 2 ≤ 1 := by
        rw [show (2 / Real.log 2) * (1 / 2 : ℝ) ^ 2 = 1 / (2 * Real.log 2) by ring, div_le_one (by linarith)]
        linarith
      nlinarith
    exact Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hkm : k = m
  · rw [hkm]
    have hlog2 : Real.log 2 > 0.69 := by have h := log2_bounds.1; norm_num at h ⊢; linarith
    have ht : t = 1 / 2 := by
      dsimp only [t]; rw [hkm]; unfold absDiff2
      have hnot : ¬ 2 * m ≤ m := by omega
      rw [if_neg hnot]
      rw [show 2 * m - m = m by omega]; field_simp [hmR.ne']
    rw [ht, Nat.choose_self, Nat.cast_one]
    have : 2 / Real.log 2 * (1 / 2 : ℝ) ^ 2 ≤ 1 := by
      rw [show (2 / Real.log 2) * (1 / 2 : ℝ) ^ 2 = 1 / (2 * Real.log 2) by ring, div_le_one (by linarith)]
      linarith
    exact Real.one_le_rpow (by norm_num) (by nlinarith)
  have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
  have hkm' : k < m := lt_of_le_of_ne hk hkm
  have hbase := choose_le_binEnt m k hk0' hkm'
  refine hbase.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  refine mul_le_mul_of_nonneg_left ?_ hmR.le
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  by_cases hle : 2 * k ≤ m
  · have ht_eq : 1 / 2 - t = (k : ℝ) / (m : ℝ) := by
      dsimp only [t]; unfold absDiff2; rw [if_pos hle]
      rw [Nat.cast_sub hle]; push_cast; field_simp [hmR.ne']; ring
    have ht1 : t < 1 / 2 := by
      have : 0 < (k : ℝ) / (m : ℝ) := div_pos (by exact_mod_cast hk0') hmR
      linarith [ht_eq]
    have hq := one_sub_binEnt_ge_quad ht0 ht1
    rw [ht_eq] at hq; linarith
  · have hgt : m < 2 * k := by omega
    have ht_eq : 1 / 2 - t = 1 - (k : ℝ) / (m : ℝ) := by
      dsimp only [t]; unfold absDiff2; rw [if_neg hle]
      rw [Nat.cast_sub hgt.le]; push_cast; field_simp [hmR.ne']; ring
    have ht1 : t < 1 / 2 := by
      have : (k : ℝ) / (m : ℝ) < 1 := (div_lt_one hmR).mpr (by exact_mod_cast hkm')
      linarith [ht_eq]
    have hq := one_sub_binEnt_ge_quad ht0 ht1
    rw [ht_eq, binEnt_symm] at hq; linarith

/-! ## 3. Active-Layer Deviation, Geometry, and `K` Bounds -/

theorem activeLayerR5_dev (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR5 n k) :
    100 * absDiff2 (mBlockR4 n) k ≤ 28 * mBlockR4 n := by
  set m := mBlockR4 n
  have hm_eq : m = n / 3 := rfl
  have hm_ge : 33333 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hkm, hCk⟩ := hact
  have hCk_ub := choose_le_quad_binEnt m k (by omega) hkm
  set t : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
  have hm1_pow : (m + 1 : ℕ) ≤ 2 ^ (m / 2000) := by
    have haux : ∀ u : ℕ, 16 ≤ u → 2000 * u + 2001 ≤ 2 ^ u := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => norm_num
      | succ u hu ih => rw [pow_succ]; omega
    have := haux (m / 2000) (by omega); omega
  have hCkR : (2 : ℝ) ^ ((m - 18 * n / 1000 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast hCk
  have hm1R : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m / 2000 : ℕ) : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast hm1_pow
  have hcomb : (2 : ℝ) ^ ((m - 18 * n / 1000 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((m / 2000 : ℕ) : ℝ) + (m : ℝ) * (1 - (2 / Real.log 2) * t ^ 2)) := by
    rw [rpow_add (by norm_num)]
    exact hCkR.trans (mul_le_mul hm1R hCk_ub (Nat.cast_nonneg _) (by positivity))
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hcomb
  have hd_le_m : 18 * n / 1000 ≤ m := by omega
  rw [Nat.cast_sub hd_le_m] at hexp
  have hd_R : ((18 * n / 1000 : ℕ) : ℝ) ≤ (18 / 1000 : ℝ) * (n : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := 18 * n) (n := 1000); push_cast at this; linarith
  have hn_le_m : (n : ℝ) ≤ 3 * (m : ℝ) + 2 := by
    have hlt : n ≤ 3 * m + 2 := by omega
    exact_mod_cast hlt
  have hm2000 : ((m / 2000 : ℕ) : ℝ) ≤ (m : ℝ) / 2000 := by
    have := Nat.cast_div_le (α := ℝ) (m := m) (n := 2000); push_cast at this; exact this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < 0.693148 := by have h := log2_bounds.2; norm_num at h ⊢; linarith
  have hm_geR : (33333 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hquad : (2 / Real.log 2) * t ^ 2 * (m : ℝ) ≤ 0.055 * (m : ℝ) := by
    linarith
  have hquad' : (2 / Real.log 2) * t ^ 2 ≤ 0.055 := le_of_mul_le_mul_right hquad hmR
  have ht2 : t ^ 2 ≤ (0.14 : ℝ) ^ 2 := by
    have h1 : 2 * t ^ 2 ≤ 0.055 * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hquad' hlog2_pos.le
      rwa [show 2 / Real.log 2 * t ^ 2 * Real.log 2 = 2 * t ^ 2 by field_simp [hlog2_pos.ne']] at this
    nlinarith
  have ht_le : t ≤ 0.14 := by nlinarith [show 0 ≤ t by dsimp only [t]; positivity]
  have hfinal : (100 : ℝ) * (absDiff2 m k : ℝ) ≤ 28 * (m : ℝ) := by
    dsimp only [t] at ht_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))] at ht_le
    linarith
  exact_mod_cast hfinal

/-- Rounding bounds for `sSumLayer`, `djLayer`, `jBigLayer`, `jSmlLayer`, `j1Layer`, `j2Layer`, `m1Layer`. -/
private theorem layer_params_approx (m k : ℕ) (hm : 33333 ≤ m) (hdev : 100 * absDiff2 m k ≤ 28 * m) :
    let t : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
    let S : ℝ := (16721939 / 1000000000 : ℝ) + 4 * t ^ 2
    let dj : ℝ := (3961 / 10000 : ℝ) * t
    0 ≤ t ∧ t ≤ 14 / 100 ∧
    (sSumLayer m k : ℝ) ≤ S * (m : ℝ) ∧ S * (m : ℝ) - 2 ≤ (sSumLayer m k : ℝ) ∧
    (djLayer m k : ℝ) ≤ dj * (m : ℝ) ∧ dj * (m : ℝ) - 1 ≤ (djLayer m k : ℝ) ∧
    djLayer m k ≤ sSumLayer m k ∧
    ((jBigLayer m k : ℝ) ≤ (S + dj) / 2 * (m : ℝ) ∧ (S + dj) / 2 * (m : ℝ) - 5 / 2 ≤ (jBigLayer m k : ℝ)) ∧
    ((jSmlLayer m k : ℝ) ≤ (S - dj) / 2 * (m : ℝ) + 1 ∧ (S - dj) / 2 * (m : ℝ) - 2 ≤ (jSmlLayer m k : ℝ)) := by
  intro t S dj
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_geR : (33333 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht1 : t ≤ 14 / 100 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]
    have hR : (100 : ℝ) * (absDiff2 m k : ℝ) ≤ 28 * (m : ℝ) := by exact_mod_cast hdev
    linarith
  have hd_eq : (absDiff2 m k : ℝ) = 2 * t * (m : ℝ) := by dsimp only [t]; field_simp [hmR.ne']
  have hS_eq : S * (m : ℝ) = (16721939 * (m : ℝ)) / 1000000000 + (absDiff2 m k : ℝ) ^ 2 / (m : ℝ) := by
    dsimp only [S]; rw [hd_eq]; field_simp [hmR.ne']; ring
  have hdj_eq : dj * (m : ℝ) = (3961 * (absDiff2 m k : ℝ)) / 20000 := by
    dsimp only [dj]; rw [hd_eq]; ring
  have hS_hi : (sSumLayer m k : ℝ) ≤ S * (m : ℝ) := by
    unfold sSumLayer; dsimp only; push_cast; rw [hS_eq]
    have h1 := Nat.cast_div_le (α := ℝ) (m := 16721939 * m) (n := 1000000000)
    have h2 := Nat.cast_div_le (α := ℝ) (m := absDiff2 m k * absDiff2 m k) (n := m)
    push_cast at h1 h2
    rw [show (absDiff2 m k : ℝ) ^ 2 = (absDiff2 m k : ℝ) * (absDiff2 m k : ℝ) by ring]
    linarith only [h1, h2]
  have hS_lo : S * (m : ℝ) - 2 ≤ (sSumLayer m k : ℝ) := by
    unfold sSumLayer; dsimp only; push_cast; rw [hS_eq]
    have h1 := Nat.lt_div_mul_add (a := 16721939 * m) (show 0 < 1000000000 by norm_num)
    have h1R : ((16721939 * m : ℕ) : ℝ) < ((16721939 * m / 1000000000 : ℕ) : ℝ) * 1000000000 + 1000000000 := by exact_mod_cast h1
    have h2 := Nat.lt_div_mul_add (a := absDiff2 m k * absDiff2 m k) (show 0 < m by omega)
    have h2R : ((absDiff2 m k * absDiff2 m k : ℕ) : ℝ) < ((absDiff2 m k * absDiff2 m k / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast h2
    push_cast at h1R h2R
    have h2' : (absDiff2 m k : ℝ) ^ 2 / (m : ℝ) - 1 ≤ ((absDiff2 m k * absDiff2 m k / m : ℕ) : ℝ) := by
      rw [show (absDiff2 m k : ℝ) ^ 2 = (absDiff2 m k : ℝ) * (absDiff2 m k : ℝ) by ring]
      rw [sub_le_iff_le_add, div_le_iff₀ hmR]; linarith
    linarith
  have hdj_hi : (djLayer m k : ℝ) ≤ dj * (m : ℝ) := by
    unfold djLayer; rw [hdj_eq]
    have h1 := Nat.cast_div_le (α := ℝ) (m := 3961 * absDiff2 m k) (n := 20000)
    push_cast at h1; linarith
  have hdj_lo : dj * (m : ℝ) - 1 ≤ (djLayer m k : ℝ) := by
    unfold djLayer; rw [hdj_eq]
    have h1 := Nat.lt_div_mul_add (a := 3961 * absDiff2 m k) (show 0 < 20000 by norm_num)
    have h1R : ((3961 * absDiff2 m k : ℕ) : ℝ) < ((3961 * absDiff2 m k / 20000 : ℕ) : ℝ) * 20000 + 20000 := by exact_mod_cast h1
    push_cast at h1R; linarith
  have hdisc : (69 / 10000 : ℝ) ≤ S - dj := by
    dsimp only [S, dj]
    nlinarith only [sq_nonneg (t - 3961 / 80000)]
  have hdj_le_S : djLayer m k ≤ sSumLayer m k := by
    have h1 : (djLayer m k : ℝ) ≤ dj * (m : ℝ) := hdj_hi
    have h2 : S * (m : ℝ) - 2 ≤ (sSumLayer m k : ℝ) := hS_lo
    have h3 : (69 / 10000 : ℝ) * (m : ℝ) ≤ (S - dj) * (m : ℝ) := mul_le_mul_of_nonneg_right hdisc hmR.le
    have : (djLayer m k : ℝ) ≤ (sSumLayer m k : ℝ) := by linarith only [h1, h2, h3, hm_geR]
    exact_mod_cast this
  have hJB_hi : (jBigLayer m k : ℝ) ≤ (S + dj) / 2 * (m : ℝ) := by
    unfold jBigLayer
    have h1 := Nat.cast_div_le (α := ℝ) (m := sSumLayer m k + djLayer m k) (n := 2)
    push_cast at h1; linarith
  have hJB_lo : (S + dj) / 2 * (m : ℝ) - 5 / 2 ≤ (jBigLayer m k : ℝ) := by
    unfold jBigLayer
    have h1 := Nat.lt_div_mul_add (a := sSumLayer m k + djLayer m k) (show 0 < 2 by norm_num)
    have h1R : ((sSumLayer m k + djLayer m k : ℕ) : ℝ) < (( (sSumLayer m k + djLayer m k) / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast h1
    push_cast at h1R; linarith
  have hJS_hi : (jSmlLayer m k : ℝ) ≤ (S - dj) / 2 * (m : ℝ) + 1 := by
    unfold jSmlLayer
    have h1 := Nat.cast_div_le (α := ℝ) (m := sSumLayer m k - djLayer m k) (n := 2)
    rw [Nat.cast_sub hdj_le_S] at h1; push_cast at h1; linarith
  have hJS_lo : (S - dj) / 2 * (m : ℝ) - 2 ≤ (jSmlLayer m k : ℝ) := by
    unfold jSmlLayer
    have h1 := Nat.lt_div_mul_add (a := sSumLayer m k - djLayer m k) (show 0 < 2 by norm_num)
    have h1R : ((sSumLayer m k - djLayer m k : ℕ) : ℝ) < (((sSumLayer m k - djLayer m k) / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast h1
    rw [Nat.cast_sub hdj_le_S] at h1R; push_cast at h1R; linarith
  exact ⟨ht0, ht1, hS_hi, hS_lo, hdj_hi, hdj_lo, hdj_le_S, ⟨hJB_hi, hJB_lo⟩, ⟨hJS_hi, hJS_lo⟩⟩

theorem activeLayerR5_params (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR5 n k) :
    let m := mBlockR4 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    m₁ ≤ m ∧ 30 * m / 100 ≤ m₁ ∧ m₁ ≤ 70 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧
      k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR4 m ∧
      1000 * j₁ ≤ 115 * m₁ ∧ 1000 * j₂ ≤ 115 * m₂ ∧
      1000 * j₁ ≥ 5 * m₁ ∧ 1000 * j₂ ≥ 5 * m₂ := by
  have hdev := activeLayerR5_dev n k hn hact
  set m := mBlockR4 n
  have hm_ge : 33333 ≤ m := by show 33333 ≤ n / 3; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_geR : (33333 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hkm : k ≤ m := hact.1
  have hap := layer_params_approx m k hm_ge hdev
  obtain ⟨ht0, ht1, hS_hi, hS_lo, hdj_hi, hdj_lo, hdj_le_S, ⟨hJB_hi, hJB_lo⟩, ⟨hJS_hi, hJS_lo⟩⟩ := hap
  set t : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
  set S : ℝ := (16721939 / 1000000000 : ℝ) + 4 * t ^ 2
  set dj : ℝ := (3961 / 10000 : ℝ) * t
  have hJB_ge_JS : jSmlLayer m k ≤ jBigLayer m k := jSmlLayer_le_jBigLayer m k
  have hdiff_hi : (jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ) ≤ dj * (m : ℝ) + 2 := by linarith
  have hdiff_lo : dj * (m : ℝ) - 7 / 2 ≤ (jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ) := by linarith
  have hS_ub : S ≤ 0.0952 := by dsimp only [S]; nlinarith only [ht0, ht1]
  have hS_lb : 0.0167 ≤ S := by dsimp only [S]; nlinarith only [sq_nonneg t]
  have hdj_ub : dj ≤ 0.0555 := by dsimp only [dj]; linarith only [ht1]
  have hdj_nn : 0 ≤ dj := by dsimp only [dj]; linarith only [ht0]
  have hJB_ub : (jBigLayer m k : ℝ) ≤ 0.0754 * (m : ℝ) := by
    have h1 : (S + dj) / 2 ≤ 0.0754 := by linarith only [hS_ub, hdj_ub]
    have h2 : (S + dj) / 2 * (m : ℝ) ≤ 0.0754 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hmR.le
    linarith only [hJB_hi, h2]
  have hJB_lb : 0.008 * (m : ℝ) ≤ (jBigLayer m k : ℝ) := by
    have h1 : 0.0083 ≤ (S + dj) / 2 := by linarith only [hS_lb, hdj_nn]
    have h2 : 0.0083 * (m : ℝ) ≤ (S + dj) / 2 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hmR.le
    linarith only [hJB_lo, h2, hm_geR]
  have hJS_lb : 0.003 * (m : ℝ) ≤ (jSmlLayer m k : ℝ) := by
    have h1 : 0.0069 ≤ S - dj := by dsimp only [S, dj]; nlinarith only [sq_nonneg (t - 3961 / 80000)]
    have h2 : 0.00345 * (m : ℝ) ≤ (S - dj) / 2 * (m : ℝ) := by nlinarith only [h1, hmR]
    linarith only [hJS_lo, h2, hm_geR]
  have hJS_ub : (jSmlLayer m k : ℝ) ≤ (jBigLayer m k : ℝ) := by exact_mod_cast hJB_ge_JS
  have hS_le : sSumLayer m k ≤ m / 10 := by
    have h2 : (sSumLayer m k : ℝ) ≤ 0.0952 * (m : ℝ) := by nlinarith only [hS_hi, hS_ub, hmR]
    have h3 : (sSumLayer m k : ℝ) ≤ ((m / 10 : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := m) (show 0 < 10 by norm_num)
      have hR : (m : ℝ) < ((m / 10 : ℕ) : ℝ) * 10 + 10 := by exact_mod_cast hlt
      linarith
    exact_mod_cast h3
  have hj_sum : jBigLayer m k + jSmlLayer m k ≤ sSumLayer m k := by
    unfold jBigLayer jSmlLayer; omega
  have hs_bd : 2 * (jBigLayer m k + jSmlLayer m k) ≤ sR4 m := by unfold sR4; omega
  have h30 : ((30 * m / 100 : ℕ) : ℝ) ≤ (m : ℝ) * 30 / 100 := by
    have := Nat.cast_div_le (α := ℝ) (m := 30 * m) (n := 100); push_cast at this; linarith
  have h70 : (m : ℝ) * 70 / 100 - 1 ≤ ((70 * m / 100 : ℕ) : ℝ) := by
    have hlt := Nat.lt_div_mul_add (a := 70 * m) (show 0 < 100 by norm_num)
    have hR : ((70 * m : ℕ) : ℝ) < ((70 * m / 100 : ℕ) : ℝ) * 100 + 100 := by exact_mod_cast hlt
    push_cast at hR; linarith
  by_cases hle : 2 * k ≤ m
  · have hk_eq : (k : ℝ) = (0.5 - t) * (m : ℝ) := by
      dsimp only [t]; unfold absDiff2; rw [if_pos hle, Nat.cast_sub hle]; push_cast; field_simp [hmR.ne']; ring
    have hm1_def : m1Layer cfgR3 m k = m - k + jBigLayer m k - jSmlLayer m k := by unfold m1Layer; rw [if_pos hle]
    have hj1_def : j1Layer cfgR3 m k = jBigLayer m k := by unfold j1Layer; rw [if_pos hle]
    have hj2_def : j2Layer cfgR3 m k = jSmlLayer m k := by unfold j2Layer; rw [if_pos hle]
    have hm1R : (m1Layer cfgR3 m k : ℝ) = (m : ℝ) - (k : ℝ) + (jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ) := by
      rw [hm1_def, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkm]
    have hm1_lbR : 0.499 * (m : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by
      rw [hm1R, hk_eq]; nlinarith only [hdiff_lo, hdj_nn, ht0, hmR, hm_geR]
    have hm1_ubR : (m1Layer cfgR3 m k : ℝ) ≤ 0.696 * (m : ℝ) := by
      rw [hm1R, hk_eq]; nlinarith only [hdiff_hi, hdj_ub, ht1, hmR, hm_geR]
    have hm1_le : m1Layer cfgR3 m k ≤ m := by exact_mod_cast (show (m1Layer cfgR3 m k : ℝ) ≤ m by linarith)
    have hm2R : ((m - m1Layer cfgR3 m k : ℕ) : ℝ) = (m : ℝ) - (m1Layer cfgR3 m k : ℝ) := Nat.cast_sub hm1_le
    have hlo30 : 30 * m / 100 ≤ m1Layer cfgR3 m k := by
      have : ((30 * m / 100 : ℕ) : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by linarith only [h30, hm1_lbR, hmR]
      exact_mod_cast this
    have hhi70 : m1Layer cfgR3 m k ≤ 70 * m / 100 := by
      have : (m1Layer cfgR3 m k : ℝ) ≤ ((70 * m / 100 : ℕ) : ℝ) := by linarith only [h70, hm1_ubR, hm_geR]
      exact_mod_cast this
    have hj1_le_m1 : j1Layer cfgR3 m k ≤ m1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (jBigLayer m k : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by linarith only [hJB_ub, hm1_lbR, hmR]
      exact_mod_cast this
    have hj1_le_k : j1Layer cfgR3 m k ≤ k := by
      rw [hj1_def]
      have : (jBigLayer m k : ℝ) ≤ (k : ℝ) := by rw [hk_eq]; nlinarith only [hJB_ub, ht1, hmR]
      exact_mod_cast this
    have hj2_le_m2 : j2Layer cfgR3 m k ≤ m - m1Layer cfgR3 m k := by
      rw [hj2_def]
      have : (jSmlLayer m k : ℝ) ≤ ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by rw [hm2R]; linarith only [hJS_ub, hJB_ub, hm1_ubR, hmR]
      exact_mod_cast this
    have hk_id : k = j1Layer cfgR3 m k + (m - m1Layer cfgR3 m k - j2Layer cfgR3 m k) := by
      rw [hm1_def, hj1_def, hj2_def] at *; omega
    have hr1_hi : 1000 * j1Layer cfgR3 m k ≤ 115 * m1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (1000 : ℝ) * (jBigLayer m k : ℝ) ≤ 115 * (m1Layer cfgR3 m k : ℝ) := by
        have h1 : (S + dj) / 2 ≤ 0.11 * (0.5 + t + dj) := by dsimp only [S, dj]; nlinarith only [ht0, ht1]
        have h2 : (S + dj) / 2 * (m : ℝ) ≤ 0.11 * ((0.5 + t + dj) * (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h1 hmR.le; linarith only [this]
        have h3 : (0.5 + t + dj) * (m : ℝ) - 7 / 2 ≤ (m1Layer cfgR3 m k : ℝ) := by rw [hm1R, hk_eq]; linarith only [hdiff_lo]
        linarith only [hJB_hi, h2, h3, hm_geR, hm1_lbR]
      exact_mod_cast this
    have hr2_hi : 1000 * j2Layer cfgR3 m k ≤ 115 * (m - m1Layer cfgR3 m k) := by
      rw [hj2_def]
      have : (1000 : ℝ) * (jSmlLayer m k : ℝ) ≤ 115 * ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by
        have h1 : (S - dj) / 2 ≤ 0.11 * (0.5 - t - dj) := by dsimp only [S, dj]; nlinarith only [ht0, ht1]
        have h2 : (S - dj) / 2 * (m : ℝ) ≤ 0.11 * ((0.5 - t - dj) * (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h1 hmR.le; linarith only [this]
        have h3 : (0.5 - t - dj) * (m : ℝ) - 2 ≤ ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by
          rw [hm2R, hm1R, hk_eq]; linarith only [hdiff_hi]
        linarith only [hJS_hi, h2, h3, hm_geR, hm2R, hm1_ubR]
      exact_mod_cast this
    have hr1_lo : 5 * m1Layer cfgR3 m k ≤ 1000 * j1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (5 : ℝ) * (m1Layer cfgR3 m k : ℝ) ≤ 1000 * (jBigLayer m k : ℝ) := by linarith only [hm1_ubR, hJB_lb, hmR]
      exact_mod_cast this
    have hr2_lo : 5 * (m - m1Layer cfgR3 m k) ≤ 1000 * j2Layer cfgR3 m k := by
      rw [hj2_def]
      have : (5 : ℝ) * ((m - m1Layer cfgR3 m k : ℕ) : ℝ) ≤ 1000 * (jSmlLayer m k : ℝ) := by
        rw [hm2R]; linarith only [hm1_lbR, hJS_lb, hmR]
      exact_mod_cast this
    refine ⟨hm1_le, hlo30, hhi70, hj1_le_m1, hj1_le_k, hj2_le_m2, hk_id, ?_, hr1_hi, hr2_hi, hr1_lo, hr2_lo⟩
    rw [hj1_def, hj2_def]; exact hs_bd
  · have hgt : m < 2 * k := by omega
    have hk_eq : (k : ℝ) = (0.5 + t) * (m : ℝ) := by
      dsimp only [t]; unfold absDiff2; rw [if_neg hle, Nat.cast_sub hgt.le]; push_cast; field_simp [hmR.ne']; ring
    have hm1_def : m1Layer cfgR3 m k = m - k - (jBigLayer m k - jSmlLayer m k) := by unfold m1Layer; rw [if_neg hle]
    have hj1_def : j1Layer cfgR3 m k = jSmlLayer m k := by unfold j1Layer; rw [if_neg hle]
    have hj2_def : j2Layer cfgR3 m k = jBigLayer m k := by unfold j2Layer; rw [if_neg hle]
    have hdj_le_mk : jBigLayer m k - jSmlLayer m k ≤ m - k := by
      have : (jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ) ≤ (m : ℝ) - (k : ℝ) := by rw [hk_eq]; dsimp only [dj] at hdiff_hi; nlinarith
      have hcast : ((jBigLayer m k - jSmlLayer m k : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hJB_ge_JS, Nat.cast_sub hkm]; exact this
      exact_mod_cast hcast
    have hm1R : (m1Layer cfgR3 m k : ℝ) = (m : ℝ) - (k : ℝ) - ((jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ)) := by
      rw [hm1_def, Nat.cast_sub hdj_le_mk, Nat.cast_sub hkm, Nat.cast_sub hJB_ge_JS]
    have hm1_lbR : 0.304 * (m : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by
      rw [hm1R, hk_eq]; nlinarith only [hdiff_hi, hdj_ub, ht1, hmR, hm_geR]
    have hm1_ubR : (m1Layer cfgR3 m k : ℝ) ≤ 0.501 * (m : ℝ) := by
      rw [hm1R, hk_eq]; nlinarith only [hdiff_lo, hdj_nn, ht0, hmR, hm_geR]
    have hm1_le : m1Layer cfgR3 m k ≤ m := by exact_mod_cast (show (m1Layer cfgR3 m k : ℝ) ≤ m by linarith)
    have hm2R : ((m - m1Layer cfgR3 m k : ℕ) : ℝ) = (m : ℝ) - (m1Layer cfgR3 m k : ℝ) := Nat.cast_sub hm1_le
    have hlo30 : 30 * m / 100 ≤ m1Layer cfgR3 m k := by
      have : ((30 * m / 100 : ℕ) : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by linarith only [h30, hm1_lbR, hmR]
      exact_mod_cast this
    have hhi70 : m1Layer cfgR3 m k ≤ 70 * m / 100 := by
      have : (m1Layer cfgR3 m k : ℝ) ≤ ((70 * m / 100 : ℕ) : ℝ) := by linarith only [h70, hm1_ubR, hm_geR]
      exact_mod_cast this
    have hj1_le_m1 : j1Layer cfgR3 m k ≤ m1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (jSmlLayer m k : ℝ) ≤ (m1Layer cfgR3 m k : ℝ) := by linarith only [hJS_ub, hJB_ub, hm1_lbR, hmR]
      exact_mod_cast this
    have hj1_le_k : j1Layer cfgR3 m k ≤ k := by
      rw [hj1_def]
      have : (jSmlLayer m k : ℝ) ≤ (k : ℝ) := by rw [hk_eq]; nlinarith only [hJS_ub, hJB_ub, ht0, hmR]
      exact_mod_cast this
    have hj2_le_m2 : j2Layer cfgR3 m k ≤ m - m1Layer cfgR3 m k := by
      rw [hj2_def]
      have : (jBigLayer m k : ℝ) ≤ ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by rw [hm2R]; linarith only [hJB_ub, hm1_ubR, hmR]
      exact_mod_cast this
    have hk_id : k = j1Layer cfgR3 m k + (m - m1Layer cfgR3 m k - j2Layer cfgR3 m k) := by
      rw [hm1_def, hj1_def, hj2_def] at *; omega
    have hr1_hi : 1000 * j1Layer cfgR3 m k ≤ 115 * m1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (1000 : ℝ) * (jSmlLayer m k : ℝ) ≤ 115 * (m1Layer cfgR3 m k : ℝ) := by
        have h1 : (S - dj) / 2 ≤ 0.11 * (0.5 - t - dj) := by dsimp only [S, dj]; nlinarith only [ht0, ht1]
        have h2 : (S - dj) / 2 * (m : ℝ) ≤ 0.11 * ((0.5 - t - dj) * (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h1 hmR.le; linarith only [this]
        have h3 : (0.5 - t - dj) * (m : ℝ) - 2 ≤ (m1Layer cfgR3 m k : ℝ) := by rw [hm1R, hk_eq]; linarith only [hdiff_hi]
        linarith only [hJS_hi, h2, h3, hm_geR, hm1_lbR]
      exact_mod_cast this
    have hr2_hi : 1000 * j2Layer cfgR3 m k ≤ 115 * (m - m1Layer cfgR3 m k) := by
      rw [hj2_def]
      have : (1000 : ℝ) * (jBigLayer m k : ℝ) ≤ 115 * ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by
        have h1 : (S + dj) / 2 ≤ 0.11 * (0.5 + t + dj) := by dsimp only [S, dj]; nlinarith only [ht0, ht1]
        have h2 : (S + dj) / 2 * (m : ℝ) ≤ 0.11 * ((0.5 + t + dj) * (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h1 hmR.le; linarith only [this]
        have h3 : (0.5 + t + dj) * (m : ℝ) - 7 / 2 ≤ ((m - m1Layer cfgR3 m k : ℕ) : ℝ) := by
          rw [hm2R, hm1R, hk_eq]; linarith only [hdiff_lo]
        linarith only [hJB_hi, h2, h3, hm_geR, hm2R, hm1_ubR]
      exact_mod_cast this
    have hr1_lo : 5 * m1Layer cfgR3 m k ≤ 1000 * j1Layer cfgR3 m k := by
      rw [hj1_def]
      have : (5 : ℝ) * (m1Layer cfgR3 m k : ℝ) ≤ 1000 * (jSmlLayer m k : ℝ) := by linarith only [hm1_ubR, hJS_lb, hmR]
      exact_mod_cast this
    have hr2_lo : 5 * (m - m1Layer cfgR3 m k) ≤ 1000 * j2Layer cfgR3 m k := by
      rw [hj2_def]
      have : (5 : ℝ) * ((m - m1Layer cfgR3 m k : ℕ) : ℝ) ≤ 1000 * (jBigLayer m k : ℝ) := by
        rw [hm2R]; linarith only [hm1_lbR, hJB_lb, hmR]
      exact_mod_cast this
    refine ⟨hm1_le, hlo30, hhi70, hj1_le_m1, hj1_le_k, hj2_le_m2, hk_id, ?_, hr1_hi, hr2_hi, hr1_lo, hr2_lo⟩
    rw [hj1_def, hj2_def, add_comm]; exact hs_bd

/-- Elementary bound `2^j * C(N, j) ≤ 2^N` whenever `5 * j ≤ N`. -/
theorem two_pow_mul_choose_le (N j : ℕ) (h : 5 * j ≤ N) :
    2 ^ j * N.choose j ≤ 2 ^ N := by
  have hjN : j ≤ N := by omega
  have h1 := choose_le_inv_binom N j hjN (p := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ j * (N.choose j : ℝ) ≤ (2 : ℝ) ^ N := by
    have hmul : (N.choose j : ℝ) ≤ (5 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) := by
      have hp0 : (0 : ℝ) < (1 / 5 : ℝ) ^ j * (1 - 1 / 5 : ℝ) ^ (N - j) := by positivity
      calc (N.choose j : ℝ) ≤ 1 / ((1 / 5 : ℝ) ^ j * (1 - 1 / 5 : ℝ) ^ (N - j)) := (le_div_iff₀ hp0).mpr (by linarith only [h1])
        _ = (5 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) := by
          rw [show (1 - 1 / 5 : ℝ) = (4 / 5 : ℝ) by norm_num, one_div_pow,
            show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, inv_pow, one_div, one_div, mul_inv, inv_inv, inv_inv]
    have hprod : (2 : ℝ) ^ j * ((5 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j)) =
        (10 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hratio : (10 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) ≤ (2 : ℝ) ^ N := by
      have hpow5 : (10 / (5 / 4) : ℝ) ^ j ≤ (2 / (5 / 4) : ℝ) ^ N := by
        have h8 : (10 / (5 / 4) : ℝ) = 8 := by norm_num
        have h85 : (2 / (5 / 4) : ℝ) = 8 / 5 := by norm_num
        rw [h8, h85]
        have hj5 : 5 * j ≤ N := h
        calc (8 : ℝ) ^ j = (8 : ℝ) ^ j := rfl
          _ ≤ ((8 / 5 : ℝ) ^ 5) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
          _ = (8 / 5 : ℝ) ^ (5 * j) := by rw [← pow_mul]
          _ ≤ (8 / 5 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hj5
      have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ N := by positivity
      have hmul2 := mul_le_mul_of_nonneg_right hpow5 hpos.le
      rw [show (10 / (5 / 4) : ℝ) ^ j * (5 / 4 : ℝ) ^ N = (10 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) by
            rw [div_pow, show (5 / 4 : ℝ) ^ N = (5 / 4 : ℝ) ^ j * (5 / 4 : ℝ) ^ (N - j) by
              rw [← pow_add, Nat.add_sub_cancel' hjN]]; field_simp,
          show (2 / (5 / 4) : ℝ) ^ N * (5 / 4 : ℝ) ^ N = (2 : ℝ) ^ N by rw [div_pow]; field_simp] at hmul2
      exact hmul2
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (hprod.le.trans hratio)
  exact_mod_cast h2

theorem activeLayerR5_K_bounds (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR5 n k) :
    let m := mBlockR4 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    let K := m₁.choose j₁ * m₂.choose j₂
    1 ≤ K ∧ K ≤ 2 ^ L0R3 n ∧
      2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ ∧ 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := by
  intro m m₁ m₂ j₁ j₂ K
  have hp := activeLayerR5_params n k hn hact
  obtain ⟨hm1, _, _, hj1, _, hj2, _, _, hr1, hr2, _, _⟩ := hp
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.choose_pos hj1) (Nat.choose_pos hj2)
  have hD1 : 2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ := two_pow_mul_choose_le m₁ j₁ (by change 1000 * j₁ ≤ 115 * m₁ at hr1; omega)
  have hD2 : 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := two_pow_mul_choose_le m₂ j₂ (by change 1000 * j₂ ≤ 115 * m₂ at hr2; omega)
  have hKL0 : K ≤ 2 ^ L0R3 n := by
    have hK_m : K ≤ 2 ^ m := by
      calc K = m₁.choose j₁ * m₂.choose j₂ := rfl
        _ ≤ (2 ^ j₁ * m₁.choose j₁) * (2 ^ j₂ * m₂.choose j₂) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
        _ ≤ 2 ^ m₁ * 2 ^ m₂ := Nat.mul_le_mul hD1 hD2
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hm1]
    exact hK_m.trans (Nat.pow_le_pow_right (by norm_num) (by unfold L0R3; show n / 3 ≤ _; omega))
  exact ⟨hK1, hKL0, hD1, hD2⟩

/-! ## 4. Global Strict Concavity of the Zero-Regime `dp` Rate Curves on `[0, 0.14]` -/

/-- Smooth function `g(x, j) = x * (1 - binEnt (j / x)) = x + j log₂ j + (x - j) log₂ (x - j) - x log₂ x`. -/
noncomputable def gEnt (x j : ℝ) : ℝ :=
  x + (j * Real.log j + (x - j) * Real.log (x - j) - x * Real.log x) / Real.log 2

theorem gEnt_eq_binEnt {x j : ℝ} (hx : 0 < x) (hj : 0 < j) (hxmj : 0 < x - j) :
    gEnt x j = x * (1 - binEnt (j / x)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold gEnt binEnt Real.logb
  have h1 : 1 - j / x = (x - j) / x := by field_simp [hx.ne']
  rw [h1, Real.log_div hj.ne' hx.ne', Real.log_div hxmj.ne' hx.ne']
  field_simp [hx.ne', hlog2]; ring

private theorem log_two_le_693148 : Real.log 2 < 0.693148 := by
  have h := log2_bounds.2; norm_num at h ⊢; linarith
private theorem log_two_ge_693147 : 0.693147 < Real.log 2 := by
  have h := log2_bounds.1; norm_num at h ⊢; linarith

/-- Exact second-derivative nonpositivity lemma:
if `f` has derivatives `f'`, `f''` on `[0, T]` with `f'' ≤ -c` on `[0, T]` (`c > 0`),
then `f t ≤ f 0 + f' 0 * t - (c / 2) * t² ≤ f 0 + (f' 0)² / (2 * c)` for all `t ∈ [0, T]`. -/
private theorem le_of_second_deriv_le {f f' f'' : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt f (f' u) u)
    (h2 : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt f' (f'' u) u)
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) T, f'' u ≤ -c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    f t ≤ f 0 + (f' 0) ^ 2 / (2 * c) := by
  let h : ℝ → ℝ := fun u => f u - f 0 - f' 0 * u + (c / 2) * u ^ 2
  let hp : ℝ → ℝ := fun u => f' u - f' 0 + c * u
  have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt h (hp u) u := by
    intro u hu
    have d1 := ((h1 u hu).sub (hasDerivAt_const u (f 0))).sub ((hasDerivAt_id' u).const_mul (f' 0))
    have d2 : HasDerivAt (fun x => (c / 2) * x ^ 2) (c * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (c / 2) using 1; ring
    convert d1.add d2 using 1; dsimp only [hp]; ring
  have hhp_deriv : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt hp (f'' u + c) u := by
    intro u hu
    have d1 := (h2 u hu).sub (hasDerivAt_const u (f' 0))
    have d2 := (hasDerivAt_id' u).const_mul c
    convert d1.add d2 using 1; ring
  have hhp_anti : AntitoneOn hp (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun u hu => (hhp_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hhp_deriv u (by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hcc : u ∈ Set.Icc 0 T := by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu
      rw [(hhp_deriv u hcc).deriv]; linarith [hbd u hcc]
  have hh_anti : AntitoneOn h (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hh_deriv u (by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hcc : u ∈ Set.Icc 0 T := by rw [interior_Icc] at hu; exact Set.Ioo_subset_Icc_self hu
      rw [(hh_deriv u hcc).deriv]
      have h0 : hp 0 = 0 := by simp [hp]
      rw [← h0]; exact hhp_anti (Set.left_mem_Icc.mpr hT) hcc hcc.1
  have hh_le0 : h t ≤ 0 := by
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]; exact hh_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  dsimp only [h] at hh_le0
  have hsq : f' 0 * t - (c / 2) * t ^ 2 ≤ (f' 0) ^ 2 / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c * t - f' 0)]
  linarith

/-- Generic second-derivative bound for `F(t) = binEnt(1/2 - t) + gEnt(x(t), j(t)) + j_o(t)`
with `x(t) = 1/2 + s * (1 + cj) * t`, `j(t) = (r0 + s * cj * t + 4 * t²)/2`, `j_o(t) = (r0 - s * cj * t + 4 * t²)/2`. -/
private theorem rate_branch_le_target (s : ℝ) (hs : s = 1 ∨ s = -1)
    {C : ℝ} (hC_poly : ∀ t ∈ Set.Icc (0 : ℝ) (14 / 100),
      let x := 1 / 2 + s * (1 + 3961 / 10000) * t
      let xp := s * (1 + 3961 / 10000)
      let j := (r0R3 + s * (3961 / 10000) * t + 4 * t ^ 2) / 2
      let jp := s * (3961 / 10000) / 2 + 4 * t
      (jp * x - j * xp) ^ 2 ≤ C * (x * j * (x - j)))
    {Klog : ℝ} (hlog_bd : ∀ t ∈ Set.Icc (0 : ℝ) (14 / 100),
      let x := 1 / 2 + s * (1 + 3961 / 10000) * t
      let j := (r0R3 + s * (3961 / 10000) * t + 4 * t ^ 2) / 2
      4 * Real.log (2 * j / (x - j)) ≤ Klog)
    (hgap : -4 + C + Klog ≤ -(1 / 5))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (14 / 100)) :
    let x := 1 / 2 + s * (1 + 3961 / 10000) * t
    let j := (r0R3 + s * (3961 / 10000) * t + 4 * t ^ 2) / 2
    let jo := (r0R3 - s * (3961 / 10000) * t + 4 * t ^ 2) / 2
    (binEnt (1 / 2 - t) + gEnt x j + jo) / 3 ≤ 4823508885 / 10000000000 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < 0.693148 := log_two_le_693148
  let cj : ℝ := 3961 / 10000
  let xF : ℝ → ℝ := fun u => 1 / 2 + s * (1 + cj) * u
  let xp : ℝ := s * (1 + cj)
  let jF : ℝ → ℝ := fun u => (r0R3 + s * cj * u + 4 * u ^ 2) / 2
  let jpF : ℝ → ℝ := fun u => s * cj / 2 + 4 * u
  let joF : ℝ → ℝ := fun u => (r0R3 - s * cj * u + 4 * u ^ 2) / 2
  let jopF : ℝ → ℝ := fun u => -s * cj / 2 + 4 * u
  let F : ℝ → ℝ := fun u => binEnt (1 / 2 - u) + gEnt (xF u) (jF u) + joF u
  let Fp : ℝ → ℝ := fun u =>
    (Real.log (1 / 2 - u) - Real.log (1 / 2 + u) +
     xp * (Real.log 2 + Real.log (xF u - jF u) - Real.log (xF u)) +
     jpF u * (Real.log (jF u) - Real.log (xF u - jF u))) / Real.log 2 + jopF u
  let Fpp : ℝ → ℝ := fun u =>
    (-1 / ((1 / 2 - u) * (1 / 2 + u)) +
     (jpF u * xF u - jF u * xp) ^ 2 / (xF u * jF u * (xF u - jF u)) +
     4 * Real.log (2 * jF u / (xF u - jF u))) / Real.log 2
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) (14 / 100),
      0 < 1 / 2 - u ∧ 0 < 1 / 2 + u ∧ 0 < xF u ∧ 0 < jF u ∧ 0 < xF u - jF u := by
    intro u hu
    have hu0 := hu.1; have hu1 := hu.2
    have h1 : 0 < 1 / 2 - u := by linarith
    have h2 : 0 < 1 / 2 + u := by linarith
    have h3 : 0 < xF u := by
      dsimp only [xF, cj]; rcases hs with rfl | rfl <;> nlinarith
    have h4 : 0 < jF u := by
      dsimp only [jF, cj]; unfold r0R3; rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (u - cj / 8)]
    have h5 : 0 < xF u - jF u := by
      dsimp only [xF, jF, cj]; unfold r0R3; rcases hs with rfl | rfl <;> nlinarith
    exact ⟨h1, h2, h3, h4, h5⟩
  have hF_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (14 / 100), HasDerivAt F (Fp u) u := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos u hu
    have hxm : 1 - (1 / 2 - u) = 1 / 2 + u := by ring
    have hdx_lg : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' u → f u ≠ 0 →
        HasDerivAt (fun z => f z * Real.log (f z)) (f' * (Real.log (f u) + 1)) u := fun {f} {f'} hf h0 =>
      (hf.mul (hf.log h0)).congr_deriv (by
        have : f u * (f' / f u) = f' := mul_div_cancel₀ f' h0
        linarith)
    -- deriv of binEnt (1/2 - u)
    have db : HasDerivAt (fun z => binEnt (1 / 2 - z))
        ((Real.log (1 / 2 - u) - Real.log (1 / 2 + u)) / Real.log 2) u := by
      have d1 : HasDerivAt (fun z => 1 / 2 - z) (-1) u := (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
      have d3 : HasDerivAt (fun z => 1 / 2 + z) 1 u := (hasDerivAt_id' u).const_add (1 / 2 : ℝ)
      have heq : (fun z => binEnt (1 / 2 - z)) =
          fun z => -((1 / 2 - z) * Real.log (1 / 2 - z) + (1 / 2 + z) * Real.log (1 / 2 + z)) / Real.log 2 := by
        funext z; unfold binEnt Real.logb; rw [show 1 - (1 / 2 - z) = 1 / 2 + z by ring]; ring
      rw [heq]
      refine (((hdx_lg d1 h1.ne').add (hdx_lg d3 h2.ne')).neg.div_const (Real.log 2)).congr_deriv ?_
      ring
    have dx : HasDerivAt xF xp u := by
      change HasDerivAt (fun z => 1 / 2 + s * (1 + cj) * z) (s * (1 + cj)) u
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (s * (1 + cj))).const_add (1 / 2 : ℝ)
    have dj : HasDerivAt jF (jpF u) u := by
      change HasDerivAt (fun z => (r0R3 + s * cj * z + 4 * z ^ 2) / 2) (s * cj / 2 + 4 * u) u
      have da := (((hasDerivAt_id' u).const_mul (s * cj)).const_add r0R3).add ((hasDerivAt_pow 2 u).const_mul (4 : ℝ))
      convert da.div_const 2 using 1; ring
    have djo : HasDerivAt joF (jopF u) u := by
      change HasDerivAt (fun z => (r0R3 - s * cj * z + 4 * z ^ 2) / 2) (-s * cj / 2 + 4 * u) u
      have da := (((hasDerivAt_id' u).const_mul (s * cj)).const_sub r0R3).add ((hasDerivAt_pow 2 u).const_mul (4 : ℝ))
      convert da.div_const 2 using 1; ring
    have dg : HasDerivAt (fun z => gEnt (xF z) (jF z))
        ((xp * (Real.log 2 + Real.log (xF u - jF u) - Real.log (xF u)) +
          jpF u * (Real.log (jF u) - Real.log (xF u - jF u))) / Real.log 2) u := by
      unfold gEnt
      have hd_num := ((hdx_lg dj h4.ne').add (hdx_lg (dx.sub dj) h5.ne')).sub (hdx_lg dx h3.ne')
      refine (dx.add (hd_num.div_const (Real.log 2))).congr_deriv ?_
      simp only [Pi.sub_apply]
      field_simp [hlog2_pos.ne']; ring
    refine ((db.add dg).add djo).congr_deriv ?_
    dsimp only [Fp]; ring
  have hFp_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (14 / 100), HasDerivAt Fp (Fpp u) u := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos u hu
    have d1 : HasDerivAt (fun z => 1 / 2 - z) (-1) u := (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
    have d2 : HasDerivAt (fun z => 1 / 2 + z) 1 u := (hasDerivAt_id' u).const_add (1 / 2 : ℝ)
    have dx : HasDerivAt xF xp u := by
      change HasDerivAt (fun z => 1 / 2 + s * (1 + cj) * z) (s * (1 + cj)) u
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (s * (1 + cj))).const_add (1 / 2 : ℝ)
    have dj : HasDerivAt jF (jpF u) u := by
      change HasDerivAt (fun z => (r0R3 + s * cj * z + 4 * z ^ 2) / 2) (s * cj / 2 + 4 * u) u
      have da := (((hasDerivAt_id' u).const_mul (s * cj)).const_add r0R3).add ((hasDerivAt_pow 2 u).const_mul (4 : ℝ))
      convert da.div_const 2 using 1; ring
    have djp : HasDerivAt jpF 4 u := by
      change HasDerivAt (fun z => s * cj / 2 + 4 * z) 4 u
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (4 : ℝ)).const_add (s * cj / 2)
    have djop : HasDerivAt jopF 4 u := by
      change HasDerivAt (fun z => -s * cj / 2 + 4 * z) 4 u
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (4 : ℝ)).const_add (-s * cj / 2)
    have dt1 := (d1.log h1.ne').sub (d2.log h2.ne')
    have dt2 := (((hasDerivAt_const u (Real.log 2)).add ((dx.sub dj).log h5.ne')).sub (dx.log h3.ne')).const_mul xp
    have dt3 := djp.mul ((dj.log h4.ne').sub ((dx.sub dj).log h5.ne'))
    refine ((((dt1.add dt2).add dt3).div_const (Real.log 2)).add djop).congr_deriv ?_
    dsimp only [Fpp]
    simp only [Pi.sub_apply]
    have hlog_eq : Real.log (2 * jF u / (xF u - jF u)) = Real.log 2 + Real.log (jF u) - Real.log (xF u - jF u) := by
      rw [Real.log_div (by positivity) h5.ne', Real.log_mul (by norm_num) h4.ne']
    have h12 : (-1 : ℝ) / (1 / 2 - u) - 1 / (1 / 2 + u) = -1 / ((1 / 2 - u) * (1 / 2 + u)) := by
      have hn1 : 1 / 2 - u ≠ 0 := h1.ne'
      have hp1 : 1 / 2 + u ≠ 0 := h2.ne'
      rw [div_sub_div _ _ hn1 hp1]; congr 1; ring
    have h345 : xp * (0 + (xp - jpF u) / (xF u - jF u) - xp / xF u) +
        jpF u * (jpF u / jF u - (xp - jpF u) / (xF u - jF u)) =
        (jpF u * xF u - jF u * xp) ^ 2 / (xF u * jF u * (xF u - jF u)) := by
      field_simp [h3.ne', h4.ne', h5.ne']; ring
    have h12' : (-1 : ℝ) / (1 / 2 - u) - 1 / (1 / 2 + u) = -1 / ((1 / 2 - u) * (1 / 2 + u)) := h12
    have hlog_c : Real.log (2 * jF u / (xF u - jF u)) = Real.log 2 + Real.log (jF u) - Real.log (xF u - jF u) := hlog_eq
    have hdiv_r : ((-1 / (1 / 2 - u) - 1 / (1 / 2 + u)) +
        xp * (0 + (xp - jpF u) / (xF u - jF u) - xp / xF u) +
        (4 * (Real.log (jF u) - Real.log (xF u - jF u)) + jpF u * (jpF u / jF u - (xp - jpF u) / (xF u - jF u)))) / Real.log 2 + 4 =
        ((-1 / (1 / 2 - u) - 1 / (1 / 2 + u)) +
        (xp * (0 + (xp - jpF u) / (xF u - jF u) - xp / xF u) + jpF u * (jpF u / jF u - (xp - jpF u) / (xF u - jF u))) +
        4 * (Real.log 2 + Real.log (jF u) - Real.log (xF u - jF u))) / Real.log 2 := by
      field_simp [hlog2_pos.ne']; ring
    have hstep : (-1 / (1 / 2 - u) - 1 / (1 / 2 + u) +
        xp * (0 + (xp - jpF u) / (xF u - jF u) - xp / xF u) +
        (4 * (Real.log (jF u) - Real.log (xF u - jF u)) + jpF u * (jpF u / jF u - (xp - jpF u) / (xF u - jF u)))) / Real.log 2 + 4 =
        ((-1 / ((1 / 2 - u) * (1 / 2 + u)) + (jpF u * xF u - jF u * xp) ^ 2 / (xF u * jF u * (xF u - jF u))) +
        4 * Real.log (2 * jF u / (xF u - jF u))) / Real.log 2 := by
      rw [hdiv_r, h12', h345, hlog_c]
    exact hstep
  have hFpp_bd : ∀ u ∈ Set.Icc (0 : ℝ) (14 / 100), Fpp u ≤ -(1 / 5) := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos u hu
    have ht1 : -1 / ((1 / 2 - u) * (1 / 2 + u)) ≤ -4 := by
      rw [div_le_iff₀ (mul_pos h1 h2)]; nlinarith [sq_nonneg u]
    have ht2 : (jpF u * xF u - jF u * xp) ^ 2 / (xF u * jF u * (xF u - jF u)) ≤ C := by
      rw [div_le_iff₀ (mul_pos (mul_pos h3 h4) h5)]
      exact hC_poly u hu
    have ht3 : 4 * Real.log (2 * jF u / (xF u - jF u)) ≤ Klog := hlog_bd u hu
    dsimp only [Fpp]
    calc _ ≤ (-(1 / 5)) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
      _ ≤ -(1 / 5) := by
        rw [div_le_iff₀ hlog2_pos]; linarith
  have hres := le_of_second_deriv_le (T := 14 / 100) (c := 1 / 5) (by norm_num) (by norm_num)
    hF_deriv hFp_deriv hFpp_bd ht
  -- Bound `F 0` and `|Fp 0|` directly from `Cert.lean` witnesses!
  have hF0 : F 0 ≤ 3 * (4823508882 / 10000000000 : ℝ) := by
    have hH := cert_r0_binEnt.1
    have hF0_eq : F 0 = 3 / 2 - (binEnt r0R3 - r0R3) / 2 := by
      dsimp only [F, xF, jF, joF]
      have hx0 : (1 / 2 + s * (1 + cj) * 0 : ℝ) = 1 / 2 := by ring
      have hj0 : (r0R3 + s * cj * 0 + 4 * 0 ^ 2) / 2 = r0R3 / 2 := by ring
      have hjo0 : (r0R3 - s * cj * 0 + 4 * 0 ^ 2) / 2 = r0R3 / 2 := by ring
      rw [hx0, hj0, hjo0, show (1 / 2 - 0 : ℝ) = 1 / 2 by norm_num, binEnt_half]
      have hr0_pos : 0 < r0R3 := by unfold r0R3; norm_num
      have h1r0_pos : 0 < 1 - r0R3 := by unfold r0R3; norm_num
      rw [gEnt_eq_binEnt (by norm_num) (by linarith) (by linarith)]
      rw [show (r0R3 / 2) / (1 / 2 : ℝ) = r0R3 by ring]
      ring
    rw [hF0_eq]; unfold r0R3 at hH ⊢; linarith
  have hFp0_abs : |Fp 0| ≤ 12 / 1000000 := by
    have hl1 := cert_log2_r0
    have hl2 := cert_log2_1r0
    have hFp0_eq : Fp 0 = s * ((1 + cj) * (1 + Real.logb 2 (1 - r0R3)) +
        (cj / 2) * (Real.logb 2 r0R3 - Real.logb 2 (1 - r0R3)) - cj / 2) := by
      dsimp only [Fp, xF, jF, jpF, jopF, xp]
      have h3 : (1 / 2 + s * (1 + cj) * 0 : ℝ) = 1 / 2 := by ring
      have h4 : ((r0R3 + s * cj * 0 + 4 * 0 ^ 2) / 2 : ℝ) = r0R3 / 2 := by ring
      have h5 : (s * cj / 2 + 4 * 0 : ℝ) = s * cj / 2 := by ring
      have h6 : (-s * cj / 2 + 4 * 0 : ℝ) = -s * cj / 2 := by ring
      rw [h3, h4, h5, h6, show (1 / 2 - r0R3 / 2 : ℝ) = (1 - r0R3) / 2 by ring,
        show (1 / 2 - 0 : ℝ) = 1 / 2 by norm_num, show (1 / 2 + 0 : ℝ) = 1 / 2 by norm_num]
      unfold Real.logb
      have hr0_pos : 0 < r0R3 := by unfold r0R3; norm_num
      have h1r0_pos : 0 < 1 - r0R3 := by unfold r0R3; norm_num
      rw [Real.log_div h1r0_pos.ne' (by norm_num), Real.log_div hr0_pos.ne' (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one]
      field_simp [hlog2_pos.ne']; ring
    rw [hFp0_eq, abs_mul]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_le]
    dsimp only [cj]; constructor <;> linarith only [hl1.1, hl1.2, hl2.1, hl2.2]
  have hsq : (Fp 0) ^ 2 ≤ (12 / 1000000 : ℝ) ^ 2 := by
    have := abs_le.mp hFp0_abs; nlinarith
  dsimp only [F, xF, jF, joF, cj] at hres hF0
  have hfin : (binEnt (1 / 2 - t) + gEnt (1 / 2 + s * (1 + 3961 / 10000) * t)
      ((r0R3 + s * (3961 / 10000) * t + 4 * t ^ 2) / 2) +
      (r0R3 - s * (3961 / 10000) * t + 4 * t ^ 2) / 2) ≤ 3 * (4823508885 / 10000000000 : ℝ) := by
    have hc : (Fp 0) ^ 2 / (2 * (1 / 5 : ℝ)) ≤ (12 / 1000000 : ℝ) ^ 2 / (2 * (1 / 5 : ℝ)) :=
      div_le_div_of_nonneg_right hsq (by norm_num)
    linarith only [hres, hF0, hc]
  linarith only [hfin]

/-- Left branch (`s = +1`) Bernstein positivity proof on `[0, 14 / 100]`. -/
theorem rateL_le_target {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (14 / 100)) :
    let x := 1 / 2 + (1 + 3961 / 10000) * t
    let j := (r0R3 + (3961 / 10000) * t + 4 * t ^ 2) / 2
    let jo := (r0R3 - (3961 / 10000) * t + 4 * t ^ 2) / 2
    (binEnt (1 / 2 - t) + gEnt x j + jo) / 3 ≤ 4823508885 / 10000000000 := by
  have h := rate_branch_le_target (s := 1) (Or.inl rfl) (C := 11 / 2) (Klog := -8 * Real.log 2)
    (fun u hu => by
      dsimp only; unfold r0R3
      set v : ℝ := u / (14 / 100)
      have hv0 : 0 ≤ v := div_nonneg hu.1 (by norm_num)
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; rw [sub_nonneg, div_le_one (by norm_num)]; exact hu.2
      have hu_eq : u = (14 / 100 : ℝ) * v := by dsimp only [v]; ring
      rw [hu_eq]
      have hid : (11 / 2 : ℝ) * ((1 / 2 + 1 * (1 + 3961 / 10000) * (14 / 100 * v)) *
            ((16721939 / 1000000000 + 1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2) *
            ((1 / 2 + 1 * (1 + 3961 / 10000) * (14 / 100 * v)) -
              (16721939 / 1000000000 + 1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2)) -
          ((1 * (3961 / 10000) / 2 + 4 * (14 / 100 * v)) *
            (1 / 2 + 1 * (1 + 3961 / 10000) * (14 / 100 * v)) -
            (16721939 / 1000000000 + 1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2 *
              (1 * (1 + 3961 / 10000))) ^ 2 =
          (1469470567280436742436359 / 400000000000000000000000000 : ℝ) * (1 - v) ^ 5 +
          5 * (1217086408546177376119619 / 400000000000000000000000000 : ℝ) * v * (1 - v) ^ 4 +
          10 * (688178331791911923722879 / 400000000000000000000000000 : ℝ) * v ^ 2 * (1 - v) ^ 3 +
          10 * (275123877978257961246139 / 400000000000000000000000000 : ℝ) * v ^ 3 * (1 - v) ^ 2 +
          5 * (264601857866281064689399 / 400000000000000000000000000 : ℝ) * v ^ 4 * (1 - v) +
          (176838995985494810052659 / 400000000000000000000000000 : ℝ) * v ^ 5 := by ring
      linarith [hid, show (0 : ℝ) ≤ (1469470567280436742436359 / 400000000000000000000000000 : ℝ) * (1 - v) ^ 5 +
          5 * (1217086408546177376119619 / 400000000000000000000000000 : ℝ) * v * (1 - v) ^ 4 +
          10 * (688178331791911923722879 / 400000000000000000000000000 : ℝ) * v ^ 2 * (1 - v) ^ 3 +
          10 * (275123877978257961246139 / 400000000000000000000000000 : ℝ) * v ^ 3 * (1 - v) ^ 2 +
          5 * (264601857866281064689399 / 400000000000000000000000000 : ℝ) * v ^ 4 * (1 - v) +
          (176838995985494810052659 / 400000000000000000000000000 : ℝ) * v ^ 5 by nlinarith only [pow_nonneg hv0 5, pow_nonneg hv1 5, mul_nonneg hv0 (pow_nonneg hv1 4), mul_nonneg (pow_nonneg hv0 2) (pow_nonneg hv1 3), mul_nonneg (pow_nonneg hv0 3) (pow_nonneg hv1 2), mul_nonneg (pow_nonneg hv0 4) hv1]])
    (fun u hu => by
      dsimp only; unfold r0R3
      have hu0 := hu.1; have hu1 := hu.2
      have hxj : 0 < 1 / 2 + 1 * (1 + 3961 / 10000) * u -
          (16721939 / 1000000000 + 1 * (3961 / 10000) * u + 4 * u ^ 2) / 2 := by nlinarith
      have hjp : 0 < (16721939 / 1000000000 + 1 * (3961 / 10000) * u + 4 * u ^ 2) / 2 := by nlinarith [sq_nonneg u]
      have hrat : 2 * ((16721939 / 1000000000 + 1 * (3961 / 10000) * u + 4 * u ^ 2) / 2) /
          (1 / 2 + 1 * (1 + 3961 / 10000) * u -
            (16721939 / 1000000000 + 1 * (3961 / 10000) * u + 4 * u ^ 2) / 2) ≤ (2 : ℝ) ^ (-2 : ℤ) := by
        rw [div_le_iff₀ hxj]; norm_num; nlinarith
      have hlg := Real.log_le_log (by positivity) hrat
      rw [Real.log_zpow] at hlg; push_cast at hlg; linarith)
    (by linarith [log_two_ge_693147]) ht
  dsimp only at h; simpa [one_mul] using h

/-- Right branch (`s = -1`) Bernstein positivity proof on `[0, 14 / 100]`. -/
theorem rateR_le_target {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (14 / 100)) :
    let x := 1 / 2 - (1 + 3961 / 10000) * t
    let j := (r0R3 - (3961 / 10000) * t + 4 * t ^ 2) / 2
    let jo := (r0R3 + (3961 / 10000) * t + 4 * t ^ 2) / 2
    (binEnt (1 / 2 - t) + gEnt x j + jo) / 3 ≤ 4823508885 / 10000000000 := by
  have h := rate_branch_le_target (s := -1) (Or.inr rfl) (C := 56 / 5) (Klog := -11 * Real.log 2)
    (fun u hu => by
      dsimp only; unfold r0R3
      set v : ℝ := u / (14 / 100)
      have hv0 : 0 ≤ v := div_nonneg hu.1 (by norm_num)
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; rw [sub_nonneg, div_le_one (by norm_num)]; exact hu.2
      have hu_eq : u = (14 / 100 : ℝ) * v := by dsimp only [v]; ring
      rw [hu_eq]
      have hid : (56 / 5 : ℝ) * ((1 / 2 + -1 * (1 + 3961 / 10000) * (14 / 100 * v)) *
            ((16721939 / 1000000000 + -1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2) *
            ((1 / 2 + -1 * (1 + 3961 / 10000) * (14 / 100 * v)) -
              (16721939 / 1000000000 + -1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2)) -
          ((-1 * (3961 / 10000) / 2 + 4 * (14 / 100 * v)) *
            (1 / 2 + -1 * (1 + 3961 / 10000) * (14 / 100 * v)) -
            (16721939 / 1000000000 + -1 * (3961 / 10000) * (14 / 100 * v) + 4 * (14 / 100 * v) ^ 2) / 2 *
              (-1 * (1 + 3961 / 10000))) ^ 2 =
          (6155530557763316257436359 / 400000000000000000000000000 : ℝ) * (1 - v) ^ 5 +
          5 * (104551636092225573226527 / 16000000000000000000000000 : ℝ) * v * (1 - v) ^ 4 +
          10 * (2155334343793040077809991 / 400000000000000000000000000 : ℝ) * v ^ 2 * (1 - v) ^ 3 +
          10 * (2710672311251169980476807 / 400000000000000000000000000 : ℝ) * v ^ 3 * (1 - v) ^ 2 +
          5 * (2243392691218128520263623 / 400000000000000000000000000 : ℝ) * v ^ 4 * (1 - v) +
          (95693934573263178770439 / 400000000000000000000000000 : ℝ) * v ^ 5 := by ring
      linarith [hid, show (0 : ℝ) ≤ (6155530557763316257436359 / 400000000000000000000000000 : ℝ) * (1 - v) ^ 5 +
          5 * (104551636092225573226527 / 16000000000000000000000000 : ℝ) * v * (1 - v) ^ 4 +
          10 * (2155334343793040077809991 / 400000000000000000000000000 : ℝ) * v ^ 2 * (1 - v) ^ 3 +
          10 * (2710672311251169980476807 / 400000000000000000000000000 : ℝ) * v ^ 3 * (1 - v) ^ 2 +
          5 * (2243392691218128520263623 / 400000000000000000000000000 : ℝ) * v ^ 4 * (1 - v) +
          (95693934573263178770439 / 400000000000000000000000000 : ℝ) * v ^ 5 by nlinarith only [pow_nonneg hv0 5, pow_nonneg hv1 5, mul_nonneg hv0 (pow_nonneg hv1 4), mul_nonneg (pow_nonneg hv0 2) (pow_nonneg hv1 3), mul_nonneg (pow_nonneg hv0 3) (pow_nonneg hv1 2), mul_nonneg (pow_nonneg hv0 4) hv1]])
    (fun u hu => by
      dsimp only; unfold r0R3
      have hu0 := hu.1; have hu1 := hu.2
      have hxj : 0 < 1 / 2 + -1 * (1 + 3961 / 10000) * u -
          (16721939 / 1000000000 + -1 * (3961 / 10000) * u + 4 * u ^ 2) / 2 := by nlinarith
      have hjp : 0 < (16721939 / 1000000000 + -1 * (3961 / 10000) * u + 4 * u ^ 2) / 2 := by
        nlinarith [sq_nonneg (u - 3961 / 80000)]
      have hrat : 2 * ((16721939 / 1000000000 + -1 * (3961 / 10000) * u + 4 * u ^ 2) / 2) /
          (1 / 2 + -1 * (1 + 3961 / 10000) * u -
            (16721939 / 1000000000 + -1 * (3961 / 10000) * u + 4 * u ^ 2) / 2) ≤ 132 / 934 := by
        rw [div_le_iff₀ hxj]; nlinarith
      have hlg := Real.log_le_log (by positivity) hrat
      have h4pow : ((132 / 934 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (-11 : ℤ) := by norm_num
      have hlg4 := Real.log_le_log (by positivity) h4pow
      rw [Real.log_pow, Real.log_zpow] at hlg4; push_cast at hlg4; linarith)
    (by linarith [log_two_ge_693147]) ht
  dsimp only at h
  convert h using 2; ring

/-! ## 5. Uniform Retained-List Bounds (`activeLayerR5_retained_core`) -/

/-- Simple Lipschitz bound on `gEnt x j` when `j/x ∈ [1/256, 1/8]`:
`|gEnt x₂ j₂ - gEnt x₁ j₁| ≤ 2 * |x₂ - x₁| + 8 * |j₂ - j₁|`. -/
private theorem gEnt_sub_le {x₁ j₁ x₂ j₂ : ℝ}
    (hx₁ : 0 < x₁) (hj₁ : 0 < j₁) (hxmj₁ : 0 < x₁ - j₁)
    (hx₂ : 0 < x₂) (hj₂ : 0 < j₂) (hxmj₂ : 0 < x₂ - j₂)
    (hlo₁ : x₁ ≤ 256 * j₁) (hhi₁ : 8 * j₁ ≤ x₁)
    (hlo₂ : x₂ ≤ 256 * j₂) (hhi₂ : 8 * j₂ ≤ x₂) :
    gEnt x₂ j₂ - gEnt x₁ j₁ ≤ 2 * |x₂ - x₁| + 8 * |j₂ - j₁| := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 0.693147 < Real.log 2 := log_two_ge_693147
  let φ : ℝ → ℝ := fun s => gEnt (x₁ + s * (x₂ - x₁)) (j₁ + s * (j₂ - j₁))
  let φp : ℝ → ℝ := fun s =>
    let xs := x₁ + s * (x₂ - x₁)
    let js := j₁ + s * (j₂ - j₁)
    ((x₂ - x₁) * (Real.log 2 + Real.log (xs - js) - Real.log xs) +
     (j₂ - j₁) * (Real.log js - Real.log (xs - js))) / Real.log 2
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let xs := x₁ + s * (x₂ - x₁)
      let js := j₁ + s * (j₂ - j₁)
      0 < xs ∧ 0 < js ∧ 0 < xs - js ∧ xs ≤ 256 * js ∧ 8 * js ≤ xs := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1; have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have ex : x₁ + s * (x₂ - x₁) = (1 - s) * x₁ + s * x₂ := by ring
    have ej : j₁ + s * (j₂ - j₁) = (1 - s) * j₁ + s * j₂ := by ring
    rw [ex, ej]
    have hpos_lin : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - s) * a + s * b := fun a b ha hb => by
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · simp; exact ha
      · have h1 : 0 ≤ (1 - s) * a := mul_nonneg hs1 ha.le
        have h2 : 0 < s * b := mul_pos hs0' hb
        linarith
    refine ⟨hpos_lin _ _ hx₁ hx₂, hpos_lin _ _ hj₁ hj₂,
      by rw [show ((1 - s) * x₁ + s * x₂) - ((1 - s) * j₁ + s * j₂) = (1 - s) * (x₁ - j₁) + s * (x₂ - j₂) by ring]; exact hpos_lin _ _ hxmj₁ hxmj₂,
      by nlinarith only [hs0, hs1, hlo₁, hlo₂], by nlinarith only [hs0, hs1, hhi₁, hhi₂]⟩
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φp s) s := by
    intro s hs
    obtain ⟨hxs, hjs, hxmjs, _, _⟩ := hseg s hs
    have dx : HasDerivAt (fun u => x₁ + u * (x₂ - x₁)) (x₂ - x₁) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (x₂ - x₁)).const_add x₁
    have dj : HasDerivAt (fun u => j₁ + u * (j₂ - j₁)) (j₂ - j₁) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (j₂ - j₁)).const_add j₁
    have hdx_lg : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' s → f s ≠ 0 →
        HasDerivAt (fun u => f u * Real.log (f u)) (f' * (Real.log (f s) + 1)) s := fun {f} {f'} hf h0 =>
      (hf.mul (hf.log h0)).congr_deriv (by
        have : f s * (f' / f s) = f' := mul_div_cancel₀ f' h0
        linarith)
    change HasDerivAt (fun u => (x₁ + u * (x₂ - x₁)) + ((j₁ + u * (j₂ - j₁)) * Real.log (j₁ + u * (j₂ - j₁)) + ((x₁ + u * (x₂ - x₁)) - (j₁ + u * (j₂ - j₁))) * Real.log ((x₁ + u * (x₂ - x₁)) - (j₁ + u * (j₂ - j₁))) - (x₁ + u * (x₂ - x₁)) * Real.log (x₁ + u * (x₂ - x₁))) / Real.log 2) (φp s) s
    have dnum := ((hdx_lg dj hjs.ne').add (hdx_lg (dx.sub dj) hxmjs.ne')).sub (hdx_lg dx hxs.ne')
    refine (dx.add (dnum.div_const (Real.log 2))).congr_deriv ?_
    dsimp only [φp]
    simp only [Pi.sub_apply]
    field_simp [hlog2_pos.ne']; ring
  have hφp_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, φp s ≤ 2 * |x₂ - x₁| + 8 * |j₂ - j₁| := by
    intro s hs
    obtain ⟨hxs, hjs, hxmjs, hlo, hhi⟩ := hseg s hs
    have hdx_bd : |(Real.log 2 + Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁))) -
        Real.log (x₁ + s * (x₂ - x₁))) / Real.log 2| ≤ 2 := by
      set xs := x₁ + s * (x₂ - x₁); set js := j₁ + s * (j₂ - j₁)
      have h1 : (7 / 8 : ℝ) ≤ (xs - js) / xs := by rw [le_div_iff₀ hxs]; linarith
      have h2 : (xs - js) / xs ≤ 1 := (div_le_one hxs).mpr (by linarith)
      have hl1 : -Real.log 2 ≤ Real.log ((xs - js) / xs) := by
        have := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ (xs - js) / xs by linarith)
        rwa [one_div, Real.log_inv] at this
      have hl2 : Real.log ((xs - js) / xs) ≤ 0 := Real.log_nonpos (by positivity) h2
      rw [Real.log_div hxmjs.ne' hxs.ne'] at hl1 hl2
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ hlog2_pos]; linarith only [hl1, hlog2_pos]
      · rw [div_le_iff₀ hlog2_pos]; linarith only [hl2, hlog2_pos]
    have hdj_bd : |(Real.log (j₁ + s * (j₂ - j₁)) -
        Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁)))) / Real.log 2| ≤ 8 := by
      set xs := x₁ + s * (x₂ - x₁); set js := j₁ + s * (j₂ - j₁)
      have h1 : (1 / 256 : ℝ) ≤ js / (xs - js) := by rw [le_div_iff₀ hxmjs]; linarith
      have h2 : js / (xs - js) ≤ 1 := (div_le_one hxmjs).mpr (by linarith)
      have hl1 : -8 * Real.log 2 ≤ Real.log (js / (xs - js)) := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ (-8 : ℤ) ≤ js / (xs - js) by norm_num; exact h1)
        rw [Real.log_zpow] at this; push_cast at this; linarith
      have hl2 : Real.log (js / (xs - js)) ≤ 0 := Real.log_nonpos (by positivity) h2
      rw [Real.log_div hjs.ne' hxmjs.ne'] at hl1 hl2
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ hlog2_pos]; linarith only [hl1, hlog2_pos]
      · rw [div_le_iff₀ hlog2_pos]; linarith only [hl2, hlog2_pos]
    dsimp only [φp]
    calc _ = (x₂ - x₁) * ((Real.log 2 + Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁))) -
              Real.log (x₁ + s * (x₂ - x₁))) / Real.log 2) +
            (j₂ - j₁) * ((Real.log (j₁ + s * (j₂ - j₁)) -
              Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁)))) / Real.log 2) := by ring
      _ ≤ |(x₂ - x₁)| * 2 + |(j₂ - j₁)| * 8 := by
        have a1 : (x₂ - x₁) * ((Real.log 2 + Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁))) -
            Real.log (x₁ + s * (x₂ - x₁))) / Real.log 2) ≤ |x₂ - x₁| * 2 :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_bd (abs_nonneg _))
        have a2 : (j₂ - j₁) * ((Real.log (j₁ + s * (j₂ - j₁)) -
            Real.log (x₁ + s * (x₂ - x₁) - (j₁ + s * (j₂ - j₁)))) / Real.log 2) ≤ |j₂ - j₁| * 8 :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdj_bd (abs_nonneg _))
        linarith
      _ = _ := by ring
  let B := 2 * |x₂ - x₁| + 8 * |j₂ - j₁|
  let h : ℝ → ℝ := fun s => φ s - B * s
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun s hs => ((hφ_deriv s hs).sub ((hasDerivAt_id' s).const_mul B)).continuousAt.continuousWithinAt
    · exact fun s hs => ((hφ_deriv s (by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs)).sub ((hasDerivAt_id' s).const_mul B)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hcc : s ∈ Set.Icc 0 1 := by rw [interior_Icc] at hs; exact Set.Ioo_subset_Icc_self hs
      have hd : HasDerivAt h (φp s - B) s :=
        ((hφ_deriv s hcc).sub ((hasDerivAt_id' s).const_mul B)).congr_deriv (by ring)
      rw [hd.deriv]; linarith only [hφp_le s hcc]
  have h01 := hh_anti (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  dsimp only [h, φ] at h01; norm_num at h01; linarith

/-- Helper: Left-side retained-list bound for any active layer `(n, k)`. -/
private theorem retained_left_le (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR5 n k) :
    let m := mBlockR4 n
    let m₁ := m1Layer cfgR3 m k
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    (m.choose k : ℝ) * (2 : ℝ) ^ ((n - 3 * m) + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
      (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
  intro m m₁ j₁ j₂
  have hm_ge : 33333 ≤ m := by show 33333 ≤ n / 3; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_le_n3 : (m : ℝ) ≤ (n : ℝ) / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 3); push_cast at this; exact this
  have hdev := activeLayerR5_dev n k hn hact
  have hp := activeLayerR5_params n k hn hact
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hr1_hi, _, hr1_lo, _⟩ := hp
  have hap := layer_params_approx m k hm_ge hdev
  obtain ⟨ht0, ht1, _, _, _, _, _, ⟨hJB_hi, hJB_lo⟩, ⟨hJS_hi, hJS_lo⟩⟩ := hap
  set t : ℝ := (absDiff2 m k : ℝ) / (2 * (m : ℝ))
  set S : ℝ := (16721939 / 1000000000 : ℝ) + 4 * t ^ 2
  set dj : ℝ := (3961 / 10000 : ℝ) * t
  have hkm : k ≤ m := hact.1
  have hk_pos : 0 < k := by
    have : (absDiff2 m k : ℝ) ≤ 0.28 * (m : ℝ) := by
      have hR : (100 : ℝ) * (absDiff2 m k : ℝ) ≤ 28 * (m : ℝ) := by exact_mod_cast hdev
      linarith
    unfold absDiff2 at this; split_ifs at this <;> by_contra h0 <;> push_cast at this <;> omega
  have hk_lt : k < m := by
    have : (absDiff2 m k : ℝ) ≤ 0.28 * (m : ℝ) := by
      have hR : (100 : ℝ) * (absDiff2 m k : ℝ) ≤ 28 * (m : ℝ) := by exact_mod_cast hdev
      linarith
    unfold absDiff2 at this; split_ifs at this <;> by_contra h0 <;>
      have hk' : k = m := by omega
    · subst hk'; omega
    · subst hk'; rw [show 2 * m - m = m by omega] at this; linarith
  have hm_le_n : m ≤ n := by show n / 3 ≤ n; omega
  have hm1_ge1 : 1 ≤ m₁ := le_trans (show 1 ≤ 30 * m / 100 by omega) hm1lo
  have hj1_pos : 0 < j₁ := by
    have h1 : 5 * m₁ ≤ 1000 * j₁ := hr1_lo
    omega
  have hj1_lt : j₁ < m₁ := by
    have h1 : 1000 * j₁ ≤ 115 * m₁ := hr1_hi
    omega
  have hCk_ub := choose_le_binEnt m k hk_pos hk_lt
  have hbin_eq : binEnt ((k : ℝ) / (m : ℝ)) = binEnt (1 / 2 - t) := by
    by_cases hle : 2 * k ≤ m
    · congr 1; dsimp only [t]; unfold absDiff2; rw [if_pos hle, Nat.cast_sub hle]; push_cast; field_simp [hmR.ne']; ring
    · rw [← binEnt_symm ((k : ℝ) / (m : ℝ))]; congr 1
      dsimp only [t]; unfold absDiff2; rw [if_neg hle, Nat.cast_sub (by omega : m ≤ 2 * k)]; push_cast; field_simp [hmR.ne']; ring
  rw [hbin_eq] at hCk_ub
  have hK1_lb := binom_ge_binEnt m₁ j₁ hj1_pos hj1_lt
  have hK1_pos : (0 : ℝ) < m₁.choose j₁ := by exact_mod_cast Nat.choose_pos hj1
  have hm1_posR : (0 : ℝ) < m₁ := by exact_mod_cast (show 0 < m₁ by omega)
  have hj1_posR : (0 : ℝ) < j₁ := by exact_mod_cast hj1_pos
  have hxmj1_posR : (0 : ℝ) < (m₁ : ℝ) - (j₁ : ℝ) := by linarith [show (j₁ : ℝ) < m₁ by exact_mod_cast hj1_lt]
  have hf_le : n - 3 * m ≤ 2 := by show n - 3 * (n / 3) ≤ 2; omega
  have hLHS : (m.choose k : ℝ) * (2 : ℝ) ^ ((n - 3 * m) + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 + (m : ℝ) * binEnt (1 / 2 - t) + gEnt (m₁ : ℝ) (j₁ : ℝ) + (j₂ : ℝ)) := by
    have hinv : 1 / (m₁.choose j₁ : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ))) := by
      rw [div_le_iff₀ hK1_pos]
      have hmul := mul_le_mul_of_nonneg_right hK1_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ))))
      rw [← rpow_add (by norm_num), show (m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ)) + -(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ)) = 0 by ring, rpow_zero] at hmul
      linarith
    have hm1n : ((m₁ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have h1 : m₁ ≤ m := hm1
      exact_mod_cast (show m₁ + 1 ≤ n + 1 by omega)
    have h2exp : (2 : ℝ) ^ ((n - 3 * m) + m₁ + j₂) ≤ (2 : ℝ) ^ (2 + (m₁ : ℝ) + (j₂ : ℝ)) := by
      rw [← rpow_natCast]; refine rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast
      have : ((n - 3 * m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hf_le
      linarith
    rw [div_eq_mul_one_div]
    calc (m.choose k : ℝ) * (2 : ℝ) ^ ((n - 3 * m) + m₁ + j₂) * (1 / (m₁.choose j₁ : ℝ))
        ≤ (2 : ℝ) ^ ((m : ℝ) * binEnt (1 / 2 - t)) * (2 : ℝ) ^ (2 + (m₁ : ℝ) + (j₂ : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ)))) :=
          mul_le_mul (mul_le_mul hCk_ub h2exp (by positivity) (by positivity))
            (hinv.trans (mul_le_mul_of_nonneg_right hm1n (by positivity))) (by positivity) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 + (m : ℝ) * binEnt (1 / 2 - t) + gEnt (m₁ : ℝ) (j₁ : ℝ) + (j₂ : ℝ)) := by
        rw [gEnt_eq_binEnt hm1_posR hj1_posR hxmj1_posR]
        calc (2 : ℝ) ^ ((m : ℝ) * binEnt (1 / 2 - t)) * (2 : ℝ) ^ (2 + (m₁ : ℝ) + (j₂ : ℝ)) *
              (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ))))
            = ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 + (m₁ : ℝ) + (j₂ : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * binEnt (1 / 2 - t)) *
                (2 : ℝ) ^ (-(m₁ : ℝ) * binEnt ((j₁ : ℝ) / (m₁ : ℝ)))) := by ring
          _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 + (m : ℝ) * binEnt (1 / 2 - t) + (m₁ : ℝ) * (1 - binEnt ((j₁ : ℝ) / (m₁ : ℝ))) + (j₂ : ℝ)) := by
              rw [← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
  refine hLHS.trans ?_
  have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hpoly : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 9 := le_self_pow₀ hn1_ge1 (by norm_num)
  suffices hexp : (m : ℝ) * binEnt (1 / 2 - t) + gEnt (m₁ : ℝ) (j₁ : ℝ) + (j₂ : ℝ) ≤
      38 + (4823508885 / 10000000000 : ℝ) * (n : ℝ) by
    calc ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 + (m : ℝ) * binEnt (1 / 2 - t) + gEnt (m₁ : ℝ) (j₁ : ℝ) + (j₂ : ℝ))
        ≤ ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ (40 + (4823508885 / 10000000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul hpoly (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
          rw [rpow_add (by norm_num)]; ring
  -- Scale `gEnt` by `1 / m` and apply `gEnt_sub_le` + `rateL_le_target` / `rateR_le_target`!
  have hg_scale : ∀ x j : ℝ, 0 < x → 0 < j → 0 < x - j →
      gEnt (x * (m : ℝ)) (j * (m : ℝ)) = (m : ℝ) * gEnt x j := by
    intro x j hx hj hxmj
    rw [gEnt_eq_binEnt (mul_pos hx hmR) (mul_pos hj hmR) (by nlinarith),
        gEnt_eq_binEnt hx hj hxmj, mul_div_mul_right _ _ hmR.ne']; ring
  by_cases hle : 2 * k ≤ m
  · let xS : ℝ := 1 / 2 + (1 + 3961 / 10000) * t
    let jS : ℝ := (S + dj) / 2
    let joS : ℝ := (S - dj) / 2
    have hdx : |(m₁ : ℝ) - xS * (m : ℝ)| ≤ 4 := by
      have hm1_def : m₁ = m - k + jBigLayer m k - jSmlLayer m k := by dsimp only [m₁]; unfold m1Layer; rw [if_pos hle]
      have hsub : (m₁ : ℝ) = (m : ℝ) - (k : ℝ) + (jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ) := by
        rw [hm1_def, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkm]
      have hmk : (m : ℝ) - (k : ℝ) = (1 / 2 + t) * (m : ℝ) := by
        dsimp only [t]; unfold absDiff2; rw [if_pos hle, Nat.cast_sub hle]; push_cast; field_simp [hmR.ne']; ring
      have hxS_eq : xS * (m : ℝ) = (1 / 2 + t) * (m : ℝ) + dj * (m : ℝ) := by dsimp only [xS, dj]; ring
      rw [hsub, hmk, hxS_eq, abs_le]; constructor <;> linarith
    have hdj1 : |(j₁ : ℝ) - jS * (m : ℝ)| ≤ 3 := by
      have hj1_def : j₁ = jBigLayer m k := by dsimp only [j₁]; unfold j1Layer; rw [if_pos hle]
      rw [hj1_def, abs_le]; dsimp only [jS]; constructor <;> linarith only [hJB_hi, hJB_lo]
    have hj2_bd : (j₂ : ℝ) ≤ joS * (m : ℝ) + 1 := by
      have hj2_def : j₂ = jSmlLayer m k := by dsimp only [j₂]; unfold j2Layer; rw [if_pos hle]
      rw [hj2_def]; dsimp only [joS]; linarith only [hJS_hi]
    have hxS_pos : 0 < xS := by dsimp only [xS]; linarith only [ht0]
    have hjS_pos : 0 < jS := by dsimp only [jS, S, dj]; nlinarith only [sq_nonneg t, ht0]
    have hxmjS_pos : 0 < xS - jS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1]
    have hxS_lo : xS ≤ 256 * jS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1, sq_nonneg t]
    have hxS_hi : 8 * jS ≤ xS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1]
    have hlip := gEnt_sub_le (x₁ := xS * (m : ℝ)) (j₁ := jS * (m : ℝ)) (x₂ := (m₁ : ℝ)) (j₂ := (j₁ : ℝ))
      (mul_pos hxS_pos hmR) (mul_pos hjS_pos hmR) (by rw [← sub_mul]; exact mul_pos hxmjS_pos hmR)
      hm1_posR hj1_posR hxmj1_posR
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxS_lo hmR.le)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxS_hi hmR.le)
      (by have : 5 * m₁ ≤ 1000 * j₁ := hr1_lo; exact_mod_cast (show m₁ ≤ 256 * j₁ by omega))
      (by have : 1000 * j₁ ≤ 115 * m₁ := hr1_hi; exact_mod_cast (show 8 * j₁ ≤ m₁ by omega))
    rw [hg_scale xS jS hxS_pos hjS_pos hxmjS_pos] at hlip
    have hrate := rateL_le_target ⟨ht0, ht1⟩
    dsimp only at hrate
    have hrate_m : (m : ℝ) * binEnt (1 / 2 - t) + (m : ℝ) * gEnt xS jS + joS * (m : ℝ) ≤
        3 * (4823508885 / 10000000000 : ℝ) * (m : ℝ) := by
      have hjS_eq : jS = (r0R3 + 3961 / 10000 * t + 4 * t ^ 2) / 2 := by dsimp only [jS, S, dj]; unfold r0R3; ring
      have hjoS_eq : joS = (r0R3 - 3961 / 10000 * t + 4 * t ^ 2) / 2 := by dsimp only [joS, S, dj]; unfold r0R3; ring
      have h1 : binEnt (1 / 2 - t) + gEnt xS jS + joS ≤ 3 * (4823508885 / 10000000000 : ℝ) := by
        rw [hjS_eq, hjoS_eq]; dsimp only [xS]; linarith only [hrate]
      have h2 := mul_le_mul_of_nonneg_right h1 hmR.le
      linarith only [h2]
    have hm_le_n3' : (m : ℝ) ≤ (n : ℝ) / 3 := hm_le_n3
    linarith only [hlip, hrate_m, hj2_bd, hm_le_n3', hdx, hdj1]
  · let xS : ℝ := 1 / 2 - (1 + 3961 / 10000) * t
    let jS : ℝ := (S - dj) / 2
    let joS : ℝ := (S + dj) / 2
    have hdx : |(m₁ : ℝ) - xS * (m : ℝ)| ≤ 4 := by
      have hm1_def : m₁ = m - k - (jBigLayer m k - jSmlLayer m k) := by dsimp only [m₁]; unfold m1Layer; rw [if_neg hle]
      have hJB_ge_JS : jSmlLayer m k ≤ jBigLayer m k := jSmlLayer_le_jBigLayer m k
      have hdj_le_mk : jBigLayer m k - jSmlLayer m k ≤ m - k := by omega
      have hsub : (m₁ : ℝ) = (m : ℝ) - (k : ℝ) - ((jBigLayer m k : ℝ) - (jSmlLayer m k : ℝ)) := by
        rw [hm1_def, Nat.cast_sub hdj_le_mk, Nat.cast_sub hkm, Nat.cast_sub hJB_ge_JS]
      have hmk : (m : ℝ) - (k : ℝ) = (1 / 2 - t) * (m : ℝ) := by
        dsimp only [t]; unfold absDiff2; rw [if_neg hle, Nat.cast_sub (by omega : m ≤ 2 * k)]; push_cast; field_simp [hmR.ne']; ring
      have hxS_eq : xS * (m : ℝ) = (1 / 2 - t) * (m : ℝ) - dj * (m : ℝ) := by dsimp only [xS, dj]; ring
      rw [hsub, hmk, hxS_eq, abs_le]; constructor <;> linarith only [hJB_hi, hJB_lo, hJS_hi, hJS_lo]
    have hdj1 : |(j₁ : ℝ) - jS * (m : ℝ)| ≤ 3 := by
      have hj1_def : j₁ = jSmlLayer m k := by dsimp only [j₁]; unfold j1Layer; rw [if_neg hle]
      rw [hj1_def, abs_le]; dsimp only [jS]; constructor <;> linarith only [hJS_hi, hJS_lo]
    have hj2_bd : (j₂ : ℝ) ≤ joS * (m : ℝ) + 1 := by
      have hj2_def : j₂ = jBigLayer m k := by dsimp only [j₂]; unfold j2Layer; rw [if_neg hle]
      rw [hj2_def]; dsimp only [joS]; linarith only [hJB_hi]
    have hxS_pos : 0 < xS := by dsimp only [xS]; linarith only [ht1]
    have hjS_pos : 0 < jS := by dsimp only [jS, S, dj]; nlinarith only [sq_nonneg (t - 3961 / 80000)]
    have hxmjS_pos : 0 < xS - jS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1]
    have hxS_lo : xS ≤ 256 * jS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1, sq_nonneg (t - 3961 / 80000)]
    have hxS_hi : 8 * jS ≤ xS := by dsimp only [xS, jS, S, dj]; nlinarith only [ht0, ht1]
    have hlip := gEnt_sub_le (x₁ := xS * (m : ℝ)) (j₁ := jS * (m : ℝ)) (x₂ := (m₁ : ℝ)) (j₂ := (j₁ : ℝ))
      (mul_pos hxS_pos hmR) (mul_pos hjS_pos hmR) (by rw [← sub_mul]; exact mul_pos hxmjS_pos hmR)
      hm1_posR hj1_posR hxmj1_posR
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxS_lo hmR.le)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hxS_hi hmR.le)
      (by have : 5 * m₁ ≤ 1000 * j₁ := hr1_lo; exact_mod_cast (show m₁ ≤ 256 * j₁ by omega))
      (by have : 1000 * j₁ ≤ 115 * m₁ := hr1_hi; exact_mod_cast (show 8 * j₁ ≤ m₁ by omega))
    rw [hg_scale xS jS hxS_pos hjS_pos hxmjS_pos] at hlip
    have hrate := rateR_le_target ⟨ht0, ht1⟩
    dsimp only at hrate
    have hrate_m : (m : ℝ) * binEnt (1 / 2 - t) + (m : ℝ) * gEnt xS jS + joS * (m : ℝ) ≤
        3 * (4823508885 / 10000000000 : ℝ) * (m : ℝ) := by
      have hjS_eq : jS = (r0R3 - 3961 / 10000 * t + 4 * t ^ 2) / 2 := by dsimp only [jS, S, dj]; unfold r0R3; ring
      have hjoS_eq : joS = (r0R3 + 3961 / 10000 * t + 4 * t ^ 2) / 2 := by dsimp only [joS, S, dj]; unfold r0R3; ring
      have h1 : binEnt (1 / 2 - t) + gEnt xS jS + joS ≤ 3 * (4823508885 / 10000000000 : ℝ) := by
        rw [hjS_eq, hjoS_eq]; dsimp only [xS]; linarith only [hrate]
      have h2 := mul_le_mul_of_nonneg_right h1 hmR.le
      linarith only [h2]
    have hm_le_n3' : (m : ℝ) ≤ (n : ℝ) / 3 := hm_le_n3
    linarith only [hlip, hrate_m, hj2_bd, hm_le_n3', hdx, hdj1]

/-- Uniform retained-list bound on both sides (Right side follows from Left by exact `k ↔ m - k` symmetry!). -/
theorem activeLayerR5_retained_core (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR5 n k) :
    let m := mBlockR4 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := (n - 3 * m) - e₁
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
      (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) ∧
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ) ≤
      (2 : ℝ) ^ (40 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ ((4823508885 / 10000000000 : ℝ) * (n : ℝ)) := by
  intro m m₁ m₂ j₁ j₂ e₁ e₂
  have he1 : e₁ = 0 := rfl
  have he2 : e₂ = n - 3 * m := by simp [e₂, he1]
  rw [he1, zero_add, he2]
  constructor
  · have hL := retained_left_le n k hn hact
    dsimp only at hL
    have hpow : (2 : ℝ) ^ (m₁ + j₂) ≤ (2 : ℝ) ^ (n - 3 * m + m₁ + j₂) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (m.choose k : ℝ) * (2 : ℝ) ^ (m₁ + j₂) / (m₁.choose j₁ : ℝ)
        ≤ (m.choose k : ℝ) * (2 : ℝ) ^ (n - 3 * m + m₁ + j₂) / (m₁.choose j₁ : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := hL
  · have hkm : k ≤ m := hact.1
    by_cases hmid : 2 * k = m
    · have hd0 : absDiff2 m k = 0 := by unfold absDiff2; rw [ite_eq_left hmid.le]; omega
      have hdj0 : djLayer m k = 0 := by unfold djLayer; rw [hd0]
      have hjb_eq : jBigLayer m k = jSmlLayer m k := by unfold jBigLayer jSmlLayer; rw [hdj0]; simp
      have hm1_eq : m₁ = m₂ := by
        dsimp only [m₁, m₂]; unfold m1Layer; rw [ite_eq_left hmid.le, hjb_eq]; omega
      have hj_eq : j₁ = j₂ := by
        dsimp only [j₁, j₂]; unfold j1Layer j2Layer; simp only [ite_eq_left hmid.le, hjb_eq]
      have hL := retained_left_le n k hn hact
      dsimp only at hL
      change (m.choose k : ℝ) * (2 : ℝ) ^ (n - 3 * m + m₂ + j₁) / (m₂.choose j₂ : ℝ) ≤ _
      rw [← hm1_eq, hj_eq]
      change (m.choose k : ℝ) * (2 : ℝ) ^ (n - 3 * m + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤ _ at hL
      rwa [hj_eq] at hL
    · have hact' : activeLayerR5 n (m - k) := by
        refine ⟨Nat.sub_le m k, ?_⟩
        rw [Nat.choose_symm hkm]; exact hact.2
      have hJB := jBigLayer_symm m k hkm
      have hJS := jSmlLayer_symm m k hkm
      have hle := jSmlLayer_le_jBigLayer m k
      have hm_sym : m1Layer cfgR3 m (m - k) = m₂ := by
        dsimp only [m₂, m₁]; unfold m1Layer
        by_cases hlt : 2 * k < m
        · have h1 : ¬ 2 * (m - k) ≤ m := by omega
          have h2 : 2 * k ≤ m := by omega
          simp only [if_neg h1, if_pos h2, hJB, hJS]; omega
        · have h1 : 2 * (m - k) ≤ m := by omega
          have h2 : ¬ 2 * k ≤ m := by omega
          have hle_mk : jBigLayer m k - jSmlLayer m k ≤ m - k := by
            have hp := activeLayerR5_params n k hn hact
            have hp_all := activeLayerR5_params n k hn hact
            have hj2_le : jBigLayer m k ≤ m - (m - k - (jBigLayer m k - jSmlLayer m k)) := by
              have h1' := hp_all.2.2.2.2.2.1; change j2Layer cfgR3 m k ≤ m - m1Layer cfgR3 m k at h1'
              unfold j2Layer m1Layer at h1'; simp only [if_neg h2] at h1'; exact h1'
            have hm1_lt : m - k - (jBigLayer m k - jSmlLayer m k) ≤ m := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
            have hjb_k : jBigLayer m k - jSmlLayer m k ≤ m - k := by
              have h30 := hp_all.2.1; change 30 * m / 100 ≤ m1Layer cfgR3 m k at h30
              unfold m1Layer at h30; simp only [if_neg h2] at h30; omega
            omega
          simp only [if_pos h1, if_neg h2, hJB, hJS]; omega
      have hj1_sym : j1Layer cfgR3 m (m - k) = j₂ := by
        dsimp only [j₂]; unfold j1Layer j2Layer
        by_cases hlt : 2 * k < m
        · simp only [if_neg (show ¬ 2 * (m - k) ≤ m by omega), if_pos (show 2 * k ≤ m by omega), hJS]
        · simp only [if_pos (show 2 * (m - k) ≤ m by omega), if_neg (show ¬ 2 * k ≤ m by omega), hJB]
      have hj2_sym : j2Layer cfgR3 m (m - k) = j₁ := by
        dsimp only [j₁]; unfold j1Layer j2Layer
        by_cases hlt : 2 * k < m
        · simp only [if_neg (show ¬ 2 * (m - k) ≤ m by omega), if_pos (show 2 * k ≤ m by omega), hJB]
        · simp only [if_pos (show 2 * (m - k) ≤ m by omega), if_neg (show ¬ 2 * k ≤ m by omega), hJS]
      have hL' := retained_left_le n (m - k) hn hact'
      dsimp only at hL'
      rw [Nat.choose_symm hkm, hm_sym, hj1_sym, hj2_sym] at hL'
      exact hL'

/-! ## 6. Concrete `Small` Decay of All Four Liu §5 `LM08-R5` Error Terms -/

noncomputable def BmaxR3 (n : ℕ) : ℝ := 32 * (n : ℝ) * (2 : ℝ) ^ ((1 / 2 ^ 32 : ℝ) * (n : ℝ))

noncomputable def U_badP_R3 (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ ((32 / 100 : ℝ) * (n : ℝ)) * BmaxR3 n *
    (2 : ℝ) ^ (-(523223092 / 1000000000 : ℝ) * (n : ℝ))

noncomputable def U_miss_R3 (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

noncomputable def U_ret_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (60 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 12 *
    (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ))

noncomputable def U_pair_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 4 * BmaxR3 n *
    (2 : ℝ) ^ ((4823508885 / 10000000000 - 482350889 / 1000000000 : ℝ) * (n : ℝ))

noncomputable def UES_R3 (n : ℕ) : ℝ := U_badP_R3 n + U_miss_R3 n + U_ret_R3 n + U_pair_R3 n

theorem small_UES_R3 : Small (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ) * UES_R3 n) := by
  have bN1 : Bd (fun n => ((n + 1 : ℕ) : ℝ)) 2 1 0 := by
    refine bd_of 2 1 0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    simp only [pow_one, zero_mul, rpow_zero, mul_one]; push_cast; linarith
  have bB : Bd BmaxR3 32 1 (1 / 2 ^ 32) := by
    refine bd_of 32 1 (1 / 2 ^ 32) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold BmaxR3; positivity, ?_⟩
    unfold BmaxR3; simp [pow_one]
  have b_badP : Bd U_badP_R3 (2 * 2 ^ 60 * 32) 2 (32 / 100 + 1 / 2 ^ 32 + -(523223092 / 1000000000)) := by
    have h := (((bN1.mul (bd_const ((2 : ℝ) ^ (60 : ℝ)) (by positivity))).mul
      (bd_exp (32 / 100))).mul bB).mul (bd_exp (-(523223092 / 1000000000)))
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
  have b_ret : Bd U_ret_R3 (2 ^ 60 * 2 ^ 12) 12 (4823508885 / 10000000000 - 482350889 / 1000000000) := by
    have h := ((bd_const ((2 : ℝ) ^ (60 : ℝ)) (by positivity)).mul bN12).mul
      (bd_exp (4823508885 / 10000000000 - 482350889 / 1000000000))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_ret_R3; positivity, le_of_eq ?_⟩
    unfold U_ret_R3; ring
  have b_pair : Bd U_pair_R3 (2 ^ 20 * 2 ^ 4 * 32) 5
      (1 / 2 ^ 32 + (4823508885 / 10000000000 - 482350889 / 1000000000)) := by
    have h := (((bd_const ((2 : ℝ) ^ (20 : ℝ)) (by positivity)).mul
      (bN1.mul (bN1.mul (bN1.mul bN1)))).mul bB).mul
      (bd_exp (4823508885 / 10000000000 - 482350889 / 1000000000))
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

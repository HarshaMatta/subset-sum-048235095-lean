import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time `O(2^((964719/2000000) n)) = O(2^(0.4823595 n))` on the bigospeedrun.com
word-RAM model, strictly surpassing the `0.48236` (`12059/25000`) bound via a 53-regime
`d_M`-adaptive Oriented-Join Alias Finder paired with the Harmonic Sketch Estimator.

# Mathematical & Formalization Architecture
Building on «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026), Yilin Liu
(icekylinx), «Exact Subset Sum Counting» (17 December 2026, §§2–5), and the Lean 4
word-RAM formalization lineage (`0.49995` by 4latte and Chiikabu Labs, assisted by
Claude Duet by Anthropic; `0.49990477` by emre9690; `0.4941` at
`pompompur-in/subset-sum-lean` commit `392d1a0`; and `0.48236` at
`xyskywalker/subset-sum-048236-lean` commit `4b23e9346389480994deec91085268b79ef43503`
by XYSkywalker), we refine the discrete-regime `d_M`-adaptive Liu §5 oriented join
to 53 regimes to push the bound from `0.48236` down to `0.4823595`:

1. **Pillar A — Harmonic Sketch Estimator (`Harmonic/*`, `HL/HsMath`, `HL/HsRec`,
   `HL/HsSketch`, `HL/HsFft`, `HL/HsTop`)**: degree-truncated harmonic sketch over dyadic
   magnitude classes, Taylor-windowed 1D radix-2 Cooley-Tukey NUFFT bucket evaluation, and
   multi-shift phase recovery on random arithmetic progressions at separate phase modulus
   `Q = 2^(4(⌊log₂ n⌋+1))`, certified at `η = 0.52323328` and worst-case step count
   `poly(n) · 2^(0.4823594 n)`.
2. **Pillar B — 53-Regime `d_M`-Adaptive Oriented-Join Alias Finder (`Liu5/*`, `HL/Liu5*`)**:
   uses larger block size `m = ⌊0.32907 n⌋` (`f = n - 3 m`) and partitions the low-deficiency
   middle-block range `d_M ∈ [0, 0.018]` into 53 contiguous regimes (`Harmonic.Cert.r4Regimes`),
   each certified with exact rational `(ρ, B₀, r, γ)` parameters (`r4Regimes_ok`) retaining the
   `2^(-d_M n)` pair-count bonus alongside our elementary `γ`-power active-layer bound
   (`choose_mul_r_pow_gamma_le`). A constant-time regime picker `r4RegimePickC` loads
   `(ρNum, B0Num)` once per `(u, P)` into registers `l5RhoN, l5B0N`, keeping a single compact
   word-RAM stage `l5StageC` with `L₀ = ⌊0.52323328 n⌋ + 1`, `cap = 2^(⌊0.4823592 n⌋ + 1)`,
   deterministic high-deficiency block-MITM fallback (`HL/Liu5Mitm`), and exact factored
   checksum verdict (`HL/Liu5Dec`) at phase modulus `Q`.
3. **Self-contained word-RAM assembly (`Numbers/R3Par`, `HL/R3Ini`, `HL/R3Top`,
   `Assembly/R3Err`, `Assembly/R3Final`, `HL/DpC`, `HL/Dp2`)**: proves bit-exact compilation
   of `r3MainS` to `r3FullRun`, total error `≤ 1/3`, and worst-case step count
   `O(2^((964719/2000000) n))` using only standard Lean axioms
   `[propext, Classical.choice, Quot.sound]`.

# Upstream Attribution
- Trusted statement `Submission/Statement.lean`: copied unchanged from
  `bigospeedrun/verifier` (`challenges/subset-sum/Statement.lean`,
  Copyright (c) 2026 fringewidth, Apache-2.0).
- Word-RAM formalization base: derived from `xyskywalker/subset-sum-048236-lean`
  (commit `4b23e9346389480994deec91085268b79ef43503`, `0.48236` by XYSkywalker),
  which builds on `pompompur-in/subset-sum-lean` (commit `392d1a0`, by 4latte and
  Chiikabu Labs, with emre9690's time analysis).
-/

theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((964719 : Rat) / 2000000) :=
  solved

#print axioms Race.bound

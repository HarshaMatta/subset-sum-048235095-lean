# Subset Sum in time O(2^(0.48236 n)), in Lean

A Lean 4 proof of

```lean
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((12059 : Rat) / 25000)
```

for the Subset Sum board of [bigospeedrun.com](https://bigospeedrun.com/subset-sum):
a randomized word-RAM program that runs in time `O(2^((12059/25000) n)) = O(2^(0.48236 n))`
on every random outcome and answers correctly with probability at least `2/3`, strictly
surpassing the `0.48238` (`24119/50000`) barrier.

- `Submission/Statement.lean` is the trusted statement, copied unchanged from
  `challenges/subset-sum/Statement.lean` of `bigospeedrun/verifier`
  (`SHA-256: 80bc6d282676fc056a220968a727ab983b8c5a280cb0d9f24561bb3c90867517`).
- `#print axioms Race.bound` reports only `[propext, Classical.choice, Quot.sound]`,
  with zero `sorry`, zero `admit`, and zero `native_decide`.
- Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b`. Check with `lake build Submission`
  (`173` Lean modules; cold build `11m 30s` with `LEAN_NUM_THREADS=4`, peak RSS `8.58 GiB`).

## Mathematical & Formalization Architecture

Building on Yilin Liu (icekylinx), «Exact Subset Sum Counting» (17 December 2026, §§2–5),
and «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026), this submission introduces
a **14-regime `d_M`-adaptive Oriented-Join Alias Finder** paired with the **Harmonic Sketch
Estimator** to push worst-case Subset Sum strictly below `0.48238` down to `0.48236`:

1. **Pillar A — Harmonic Sketch Estimator (`Harmonic/*` + `HL/Hs*`)**: degree-truncated
   harmonic sketch over dyadic magnitude classes (`F_hs n = ⌊11n/5⌋`, `Lm = ⌊0.4823599 n⌋`,
   `TRec = 3n`), Taylor-windowed 1D radix-2 Cooley-Tukey NUFFT bucket evaluation (`HL/HsFft`),
   and multi-shift phase recovery (`HL/HsRec`, `HL/HsTop`) on random arithmetic progressions
   at separate power-of-2 phase modulus `Q = 2^(4(⌊log₂ n⌋ + 1))`, certified at
   `η = 0.52323388` (`Harmonic.Cert`) with worst-case step count `poly(n) · 2^(0.4823599 n)`.
2. **Pillar B — 14-Regime `d_M`-Adaptive Oriented-Join Alias Finder (`Liu5/*` + `HL/Liu5*`)**:
   uses a larger middle/side block size `m = ⌊0.32879 n⌋` (`f = n - 3m`) and partitions the
   low-deficiency middle-block range `d_M ∈ [0, 0.018]` into 14 contiguous certified regimes
   (`Harmonic.Cert.r4Regimes`), each with exact rational `(ρ, B₀, r, γ)` parameters
   (`r4Regimes_ok`, `r4Regimes_chain`). Rather than dropping the `2^(-d_M n)` pair-count
   bonus at the worst-case boundary, each regime retains the `d_M`-dependent factor alongside
   our elementary `γ`-power active-layer bound (`choose_mul_r_pow_gamma_le`). At runtime, a
   constant-time regime picker `r4RegimePickC` loads `(ρNum, B0Num)` once per `(u, P)` into
   registers `l5RhoN, l5B0N`, keeping a single compact word-RAM stage `l5StageC` with
   `L₀ = ⌊0.52323388 n⌋ + 1`, `capR3 n = 2^(⌊0.4823597 n⌋ + 1)`, deterministic high-deficiency
   block-MITM fallback (`HL/Liu5Mitm`, rate `0.48201 < 0.48236`), and exact factored checksum
   verdict (`HL/Liu5Dec`) bridged to Pillar A at phase modulus `Q`.
3. **Self-contained word-RAM assembly (`Numbers/R3Par`, `HL/R3Ini`, `HL/R3Top`,
   `Assembly/R3Err`, `Assembly/R3Final`, `HL/DpC`, `HL/Dp2`)**: splits inputs at
   `12 n ≤ 25 · x.bits` (exact 0/1-knapsack DP at `0.48 n < 0.48236 n` for small inputs;
   word length `w ≥ 5.92 n + 7` for the main branch), proves bit-exact compilation of
   `r3MainS` to `r3FullRun`, total error `≤ 1/3`, and worst-case step count
   `O(2^((12059/25000) n))`.

## Credit

Derived from the `0.4941` Lean 4 formalization at `pompompur-in/subset-sum-lean`
(commit `392d1a0`) by 4latte and Chiikabu Labs, assisted by Claude Duet by Anthropic,
building on the `0.49995` formalization (4latte and Chiikabu Labs) and emre9690's
sharper time analysis (`0.49990477`).

Builds on Yilin Liu (icekylinx), «Exact Subset Sum Counting» (17 December 2026, §§2–5),
and «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026).

`Submission/Statement.lean` is Copyright (c) 2026 fringewidth, released under Apache-2.0
as part of `bigospeedrun/verifier`.

## Layout

- `Submission.lean`: exports `Race.bound`.
- `Submission/Statement.lean`: unchanged trusted statement.
- `Submission/Fast/Main.lean`: main theorem `solved`.
- `Submission/Fast/Harmonic/*` and `Submission/Fast/HL/Hs*.lean`:
  pure-math and word-RAM formalization of the Harmonic Sketch Estimator, 14-regime and
  Pillar A rational certificates, Taylor NUFFT, and multi-shift phase recovery.
- `Submission/Fast/Liu5/*` and `Submission/Fast/HL/Liu5*.lean`:
  pure-math and word-RAM formalization of the 14-regime `d_M`-adaptive Liu §5 oriented-join
  alias enumeration, deterministic high-deficiency block-MITM, and factored checksum verdict.
- `Submission/Fast/Numbers/R3Par.lean`, `Submission/Fast/HL/{R3Ini,R3Top,DpC,Dp2}.lean`,
  and `Submission/Fast/Assembly/{R3Err,R3Final}.lean`:
  asymptotic rates, total error bound `≤ 1/3`, and final dispatcher assembly.

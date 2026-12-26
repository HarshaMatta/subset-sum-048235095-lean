import Submission.Fast.Assembly.R3Final

/-! # `SolvedInTime (964719 / 2000000)` (`= 0.4823595`)

Top-level wiring of the Route 4A (`LM08-R4A`) Subset Sum solver:
- Large inputs (`12 * n ≤ 25 * x.bits`): Harmonic Sketch Estimator (`Harmonic/*`, `HL/Hs*`)
  paired with our 53-regime `d_M`-adaptive Oriented-Join Alias Finder (`Liu5/*`, `HL/Liu5*`),
  plus deterministic exact high-deficiency block-MITM (`HL/Liu5Mitm`).
- Small inputs (`25 * x.bits < 12 * n`): exact 0/1-knapsack dynamic programming (`HL/DkC`). -/

theorem solved : BigOSpeedrun.SubsetSum.SolvedInTime ((964719 : Rat) / 2000000) :=
  SS.Fast.Impl.HL.r3_solved

#print axioms solved

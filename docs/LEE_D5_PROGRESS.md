# Lee D.5 proof — v0.10.0

**ANNSで必要なLee D.5の正の有限階・自律系版は証明済みです。** `ANNS.Inputs.flowRegularity` が従来の `FlowRegularity` 命題を証明します。I.4.17–I.4.19は外部入力の引数を必要としません。すべての有限階に適用してC∞版も得ています。

Source: John M. Lee, *Introduction to Smooth Manifolds*, second edition (2013), Theorem D.5 and its proof, printed pp. 667–671 (PDF pp. 681–685). ANNS invokes it after I.4.18 and in the Appendix solution on p. 814. The source fingerprint and former uses are preserved under `discharged_inputs` in [external-inputs.json](external-inputs.json). No reference PDF is distributed.

## Exact scope

For every positive integer k, every actual `IsTimeFlow` of a Ck autonomous vector field on an open subset of a finite-dimensional real normed space is jointly Ck on its **whole original open time/initial-point domain**. Neither initial-point differentiability nor a smaller final time interval is assumed. This is exactly the former external proposition used by the three numbered results. The broader k=0 locally Lipschitz wording of Lee's original theorem is not claimed by `flowRegularity`; joint continuity for C1 fields was already proved independently.

## Proof and reusable interfaces

| Step | Proven interface | File |
| --- | --- | --- |
| Uniform nonlinear calculus | `contDiff_postcomp`: composition by a Ck map is Ck on C(X,E), for compact X; its derivative is the pointwise derivative multiplier | [CurveSuperposition](../ANNS/ChapterI/CurveSuperposition.lean) |
| Integration | `primitiveCLM`: the actual Volterra operator on C([0,1],E), with norm at most one | [SmoothPicard](../ANNS/ChapterI/SmoothPicard.lean) |
| Picard equation | `contDiff_picard`: `(t,x,g) ↦ (s ↦ x + t • ∫₀ˢ v(g(u)) du)` is jointly Ck | [SmoothPicard](../ANNS/ChapterI/SmoothPicard.lean) |
| Vertical invertibility | `picard_vertical_derivative_zero`: the curve derivative vanishes at t=0; `contDiffAt_picard_fixedPoints` applies the proved implicit-function interface | [SmoothPicard](../ANNS/ChapterI/SmoothPicard.lean) |
| Actual solutions | `IsTimeFlow.picard_rescaledCurve`: the fundamental theorem of calculus proves the fixed-point equation for the actual rescaled flow curves | [FlowSmoothInitial](../ANNS/ChapterI/FlowSmoothInitial.lean) |
| Local field | `exists_global_extension`: a smooth cutoff map into a small ball gives a global Ck representative agreeing near the point | [LocalSmoothExtension](../ANNS/ChapterI/LocalSmoothExtension.lean) |
| Initial point and time | `IsTimeFlow.contDiffAt_initial`: joint Ck regularity at (0,x), for the original locally Ck field | [FlowSmoothInitial](../ANNS/ChapterI/FlowSmoothInitial.lean) |
| Full interval | `IsTimeFlow.contDiffOn`: shifted-flow uniqueness and a nonempty closed-and-open set of good times give the full original domain | [FlowSmoothContinuation](../ANNS/ChapterI/FlowSmoothContinuation.lean) |
| Numbered results | `Inputs.flowRegularity`, `theorem_4_17`, `miniExercise_4_18`, `corollary_4_19` | [FlowRegularity](../ANNS/ChapterI/FlowRegularity.lean) |

The uniform derivative estimate in the first step uses compactness and the mean-value theorem; pointwise differentiability is not substituted for differentiability in the curve-space norm. The Picard calculus takes place on the full Banach space of continuous curves. The earlier closed subset of ball-valued Lipschitz curves remains the correct space for the contraction existence proof, but is not used as the domain of the implicit-function theorem.

The general fixed-point and flow-continuity results from v0.9.0 remain available in [SmoothFixedPoints](../ANNS/ChapterI/SmoothFixedPoints.lean), [FlowContinuity](../ANNS/ChapterI/FlowContinuity.lean) and [FlowContinuation](../ANNS/ChapterI/FlowContinuation.lean). The nonlinear squaring/Picard examples and the former input proposition are compiled in [FrechetAndFlows](../Examples/FrechetAndFlows.lean).

## API migration and trust

Remove the former first `regularity` argument when calling I.4.17, I.4.18 or I.4.19. `Inputs.FlowRegularity` remains as a useful specification; it is proved by `Inputs.flowRegularity`.

There are no active external mathematical inputs. The transitive audit allows only `propext`, `Classical.choice` and `Quot.sound`. See [verification evidence](VERIFICATION.md).

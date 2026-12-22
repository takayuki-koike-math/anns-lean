import ANNS
import Lean

set_option maxRecDepth 4096

/- Independent audit of the statements and proof terms for the additional entry points. -/
namespace DirectCheck
open Lean Elab Command

private def dependencies (v : ConstantInfo) : Array Name :=
  let t := v.type.getUsedConstants
  match v with
  | .defnInfo a => t ++ a.value.getUsedConstants
  | .thmInfo a => t ++ a.value.getUsedConstants
  | .opaqueInfo a => t ++ a.value.getUsedConstants
  | .inductInfo a => t ++ a.ctors.toArray
  | .recInfo a => a.rules.foldl (fun deps rule => deps ++ rule.rhs.getUsedConstants) t
  | _ => t

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let banned : Array Name := #[
    `ANNS.ChapterIII.Dynamics.Quadratic.FiniteEstimate,
    `ANNS.ChapterIII.IntersectionCup.Triangulable,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation,
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  for n in banned do
    if (kernel.find? n).isNone then throwError m!"missing negative control {n}"
  let goals : Array Name := #[`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_around,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_compact_cells,`ANNS.ChapterIII.Dynamics.Reflection.symmetry,`ANNS.ChapterIII.Dynamics.Reflection.Boundary.inner_agreement,`ANNS.ChapterIII.Dynamics.remark_3_11_smooth,`ANNS.ChapterIII.Dynamics.remark_3_12_transfer,`ANNS.ChapterIII.Dynamics.remark_3_13_ii,`ANNS.ChapterIII.Dynamics.Quadratic.Linearizable.term_bound,`ANNS.ChapterIII.Dynamics.Quadratic.Linearizable.exponential,`ANNS.ChapterIII.Dynamics.Quadratic.unbounded_terms,`ANNS.ChapterIII.Dynamics.Fatou.Flower.converges_iff,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverted_analytic,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverted_inj,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inverted_simple,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.regularPart_eval,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.regularPart_unit,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.growth,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskMap_eq,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskQuotient_regular,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskQuotient_one,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.second_coefficient,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskMap_normalized,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskMap_injective,`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.diskMap_omits]
  let mut pending := goals
  let mut seen : Std.HashSet Name := {}
  for root in goals do seen := seen.insert root
  let mut i := 0
  while i < pending.size do
    let k := pending[i]!
    i := i + 1
    let some v := kernel.find? k | throwError m!"missing declaration {k}"
    if banned.contains k then throwError m!"banned dependency {k}"
    if let .axiomInfo _ := v then
      unless #[`propext,`Classical.choice,`Quot.sound].contains k do
        throwError m!"axiom {k}"
    for dep in dependencies v do
      unless seen.contains dep do
        pending := pending.push dep
        seen := seen.insert dep
  logInfo m!"TARGET_INPUT_FREE roots={goals.size} reachable={seen.size} excluded={banned.size}"

end DirectCheck

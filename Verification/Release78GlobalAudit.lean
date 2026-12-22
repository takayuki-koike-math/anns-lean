import ANNS
import Lean

set_option maxRecDepth 4096

/- Independent audit of the statements and proof terms for the additional entry points. -/
namespace GlobalCheck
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
    `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  for n in banned do
    if (kernel.find? n).isNone then throwError m!"missing negative control {n}"
  let goals : Array Name := #[`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.semianalytic_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.real_zero_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.real_triangulation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ambient_triangulation_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_closed_space,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.compact_homology_global]

  let real := `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.real_triangulation
  let input := `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation
  let some (.thmInfo solved) := kernel.find? real | throwError "proof missing"
  unless solved.type == mkConst input do throwError "wrong type"
  let closed : Array Name := #[`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ambient_triangulation_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.compact_homology_global]
  for root in goals do
    let some (.thmInfo t) := kernel.find? root | throwError m!"not a theorem {root}"
    if root != real && t.type.getUsedConstants.contains input then
      throwError m!"external parameter {root}"
    if closed.contains root && !t.value.getUsedConstants.contains real then
      throwError m!"missing application of the proof {root}"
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
  logInfo m!"GLOBAL_PROOF_OK roots={goals.size} reachable={seen.size} excluded={banned.size}"

end GlobalCheck

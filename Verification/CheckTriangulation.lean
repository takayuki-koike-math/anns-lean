import ANNS.Riemann.Triangulation
import Lean.Util.CollectAxioms

open Lean Elab Command
open scoped Manifold ContDiff

theorem checkCompactRiemann :
    ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
      [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y],
      ANNS.SimplicialStars.Triangulable Y :=
  fun Y _ _ _ _ _ => ANNS.Riemann.compact_riemann_triangulable Y

set_option pp.fullNames true
set_option pp.universes true
#check @ANNS.Riemann.compact_riemann_triangulable
#print ANNS.SimplicialStars.Triangulable
#print ANNS.SimplicialStars.Triangulation
#print axioms ANNS.Riemann.compact_riemann_disc_tiling
#print axioms ANNS.Riemann.DiscTiling.common_subdivision
#print axioms ANNS.Riemann.DiscTiling.triangulable
#print axioms ANNS.Riemann.compact_riemann_triangulable
#print axioms checkCompactRiemann

run_cmd do
  let env ← getEnv
  let ns := env.constants.fold (init := #[]) fun acc n _ =>
    if (`ANNS.Riemann).isPrefixOf n then acc.push n else acc
  if ns.isEmpty then throwError "no Riemann declarations"
  for n in ns do
    for a in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"
  logInfo m!"PASS | {ns.size} ANNS.Riemann declarations | no additional axioms"

import ANNS.ChapterIII.PlaneDivisors
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.prime
#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_curve
#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_cusp
#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.example_2_64_monomial
#print axioms ANNS.ChapterIII.ComplexGeometry.PlaneCusp.laurent_pole

private def checkReferences (src : Name) (needed avoided : List Name) : CommandElabM Unit := do
  let kernel := (← getEnv).toKernelEnv
  let mut pending := #[src]
  let mut seen : Std.HashSet Name := {}
  let mut i := 0
  while i < pending.size do
    let k := pending[i]!
    i := i+1
    if seen.contains k then continue
    seen := seen.insert k
    let some v := kernel.find? k | throwError "unknown declaration {k}"
    if let .axiomInfo _ := v then
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throwError "unexpected axiom {k} in {src}"
    for n in v.type.getUsedConstants do
      if !seen.contains n then pending := pending.push n
    let more := match v with
      | .defnInfo a => a.value.getUsedConstants
      | .thmInfo a => a.value.getUsedConstants
      | .opaqueInfo a => a.value.getUsedConstants
      | .inductInfo a => a.ctors.toArray
      | _ => #[]
    for n in more do
      if !seen.contains n then pending := pending.push n
  for n in needed do
    unless seen.contains n do throwError "{src} does not use {n}"
  for n in avoided do
    if seen.contains n then throwError "{src} depends on {n}"
  logInfo m!"SOURCE_OK {src} reachable={seen.size} required={needed} excluded={avoided}"

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.prime
    [`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.irreducible,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.missing,`Oka.Cusp.no_regular_parameter,`Oka.Third.baseChange,`ANNS.ChapterIII.Weierstrass.theorem_1_33,`ANNS.ChapterIII.VanishingOrder.expansion,`ANNS.ChapterIII.VanishingOrder.germ_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_origin
    [`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.polynomial_order,`ANNS.ChapterIII.VanishingOrder.pointOrder_le_radial,`ANNS.ChapterIII.VanishingOrder.one_variable] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.prime_germ_order,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.prime_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.prime_order,`Oka.Cusp.right] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_cusp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_single,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.zeroDivisor_single,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.prime,`Oka.Cusp.no_regular_parameter,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.example_2_64_monomial
    [`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_monomial,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.axis_irreducible,`ANNS.ChapterIII.ComplexGeometry.Node.prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_mul,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_pow,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PlaneCusp.laurent_pole
    [`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_laurent,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.distinct,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_axis,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]

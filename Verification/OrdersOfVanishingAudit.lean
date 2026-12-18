import ANNS.ChapterIII.OrdersOfVanishing
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.VanishingOrder.definition_2_61
#print axioms ANNS.ChapterIII.VanishingOrder.minimum_degree
#print axioms ANNS.ChapterIII.VanishingOrder.disc_order
#print axioms ANNS.ChapterIII.VanishingOrder.pointOrder_mul
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.definition_2_62
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.exponent_mul
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.ord_top
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.general_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.transverse_line
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.chart_exponent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.section_exponent
#print axioms ANNS.ChapterIII.VanishingOrder.first_jet
#print axioms ANNS.ChapterIII.VanishingOrder.example_2_62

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
  checkReferences `ANNS.ChapterIII.VanishingOrder.definition_2_61
    [`ANNS.ChapterIII.VanishingOrder.pointOrder_equiv,`ANNS.ChapterIII.VanishingOrder.mem_iff_coefficients,`ANNS.ChapterIII.VanishingOrder.ray_derivative,`ANNS.ChapterIII.VanishingOrder.initial_power,`ANNS.ChapterIII.Weierstrass.maximal_eq_coordinates,`ANNS.ChapterIII.Hardy.block_coefficients,`ANNS.ChapterIII.Hardy.coeff_finitePoly,`Oka.Cartan.hadamard,`HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace,`MvPolynomial.funext] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.VanishingOrder.minimum_degree
    [`ANNS.ChapterIII.VanishingOrder.definition_2_61,`ANNS.ChapterIII.VanishingOrder.pointOrder_top,`Ideal.iInf_pow_eq_bot_of_isLocalRing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.VanishingOrder.disc_order
    [`ANNS.ChapterIII.VanishingOrder.one_variable,`natCast_le_analyticOrderAt] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.VanishingOrder.pointOrder_mul
    [`ANNS.ChapterIII.VanishingOrder.common_line,`ANNS.ChapterIII.VanishingOrder.radial_mul,`analyticOrderAt_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.definition_2_62
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.prime_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.Represents.coprime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.cancel_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.exceptional_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.AtLeast.local_factor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.generator_squarefree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.has_branch,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.identity,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.exists_generator,`emultiplicity_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.exponent_mul
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.prime_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.prime_equation,`emultiplicity_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.ord_top
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.zero_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.propagate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.exponent_eq_top] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.general_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.smooth_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.parameter_drop,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.general_factor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.lifts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.parameters_bound,`Submodule.le_of_le_smul_of_le_jacobson] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.transverse_line
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.disc_point,`ANNS.ChapterIII.VanishingOrder.disc_test,`Oka.Third.baseChange] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.chart_exponent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.chart_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.hyperplane_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.ideal_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.map_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.stalk_order,`ANNS.ChapterIII.VanishingOrder.axis_power,`ANNS.ChapterIII.VanishingOrder.axis_divides,`ANNS.ChapterIII.VanishingOrder.mul_coefficient,`Oka.Cartan.slope_hol,`MvPolynomial.coeff_X_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.section_exponent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.section_division,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.Regular.quotient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.witness,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.definition_2_62] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.VanishingOrder.first_jet
    [`ANNS.ChapterIII.VanishingOrder.jet_criterion,`ANNS.ChapterIII.VanishingOrder.deriv_mul_z,`ANNS.ChapterIII.VanishingOrder.axis_divides,`Oka.Cartan.slope_hol] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.VanishingOrder.example_2_62
    [`ANNS.ChapterIII.VanishingOrder.axis_prime,`ANNS.ChapterIII.VanishingOrder.axis_order,`ANNS.ChapterIII.VanishingOrder.distinct,`ANNS.ChapterIII.VanishingOrder.germ_mul,`emultiplicity_mul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]

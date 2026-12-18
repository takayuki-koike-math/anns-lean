import ANNS.ChapterIII.PrincipalDivisors
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.zeros_hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.dvd_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.recover_signed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.sheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.stalkEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.global_holomorphic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.definition_2_67
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.weilEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.effective_compare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.definition_2_64
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisorOn_ker
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.quotient_around
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_quotient
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_holomorphic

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.zeros_hypersurface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.zeros_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hypersurface_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.analytic_zeros] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.amount_component,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.amount_ne,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.dvd_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.global_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.prime_order,`UniqueFactorizationMonoid.dvd_iff_emultiplicity_le,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.recover_signed
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_product_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.generator_squarefree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.near_product,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.sheaf
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.quotients,`TopCat.subpresheafToTypes.isSheaf] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.stalkEquiv
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.value_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.value_surjective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.local_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.extend,`IsLocalization.surj] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.global_holomorphic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.holomorphic_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.glue,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.Regular.quotient] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.definition_2_67
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Defines.overlap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.compatible_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.principal_eq_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.holUnits_local] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.weilEquiv
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.decompose,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.local_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.coprime_near,`UniqueFactorizationMonoid.exists_reduced_factors,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pair.compare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.associated_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.recover_signed,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.effective_compare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.ofWeil_effective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.dvd_iff,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.definition_2_64
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_section,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisor_div,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.toWeil_family,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisorOn_ker
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.restrict_zeroDivisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.restrict_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.exponent_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.kernel,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.quotient_around
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.local_unit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisorOn_section,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisorOn_div,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_quotient
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_meromorphic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.local_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.equation_iff,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.local_holomorphic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.effective_compare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.toWeil_ofWeil,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.divisorOn_iff,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]

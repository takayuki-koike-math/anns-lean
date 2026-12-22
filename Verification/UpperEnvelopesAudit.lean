import ANNS.ChapterIII.UpperEnvelopes
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.least_envelope
#print axioms ANNS.ChapterIII.Plurisubharmonic.Envelope.LocallyBounded.formula
#print axioms ANNS.ChapterIII.Plurisubharmonic.Envelope.proposition_2_86
#print axioms ANNS.ChapterIII.Plurisubharmonic.Envelope.moving_limit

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.envelope_chart,`ANNS.ChapterIII.Plurisubharmonic.Envelope.proposition_2_86,`ANNS.ChapterIII.Plurisubharmonic.Envelope.coord] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.least_envelope
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86,`ANNS.ChapterIII.Plurisubharmonic.Envelope.least] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Envelope.LocallyBounded.formula
    [`ANNS.ChapterIII.Plurisubharmonic.Envelope.open_formula] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Envelope.proposition_2_86
    [`ANNS.ChapterIII.Plurisubharmonic.Envelope.peak_bound,`ANNS.ChapterIII.Plurisubharmonic.Envelope.moving_limit,`ANNS.ChapterIII.Plurisubharmonic.Slice.circle_tendsto,`ANNS.ChapterIII.Plurisubharmonic.disk_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Envelope.moving_limit
    [`ANNS.ChapterIII.Plurisubharmonic.Envelope.moving_inf,`ANNS.ChapterIII.Plurisubharmonic.Envelope.peak_upper,`generalized_tube_lemma] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

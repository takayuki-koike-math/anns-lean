import ANNS.ChapterIII.CurveUnitaryCriterion

noncomputable section
open TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Dolbeault.ScalarForms
open Dolbeault.ScalarForms.Smooth HodgeVolume MeasureTheory
open AnalyticGeometry.Potentials.FlatLines CurveIntegration

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {b : A.Pure 1}
    (G : Fundamental.Metric b)

example (u : Sections A ⊤ 1 0) : evaluate G (anti u) = 0 :=
  stokes_anti G u

example (u : Sections A ⊤ 0 1) : evaluate G (hol u) = 0 :=
  stokes_hol G u

example : evaluate G (volumeForm G) = ((dV G).real univ : ℂ) :=
  eval_volume G

example [Nonempty X] : Function.Surjective (traceMap G) :=
  trace_surjective G

variable [ConnectedSpace X]

example : Function.Bijective (traceMap G) :=
  ⟨trace_injective G,trace_surjective G⟩

example (w : Sections A ⊤ 1 1) :
    evaluate G w = 0 ↔ ∃ u : Sections A ⊤ 1 0, anti u = w :=
  zero_iff G w

example (w : Sections A ⊤ 1 1) :
    Exact w ↔ evaluate G w = 0 :=
  ⟨zero_of_exact G w,exact_of_zero G w⟩

variable [SecondCountableTopology X] (L : HolBundle.Object A 1) (h : L.data.Metric)

example : HasFlatStructure L ↔ Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0 :=
  unitary_iff_integral_zero G L h

example (e : Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0) :
    ∃ f : Sections A ⊤ 0 0, bar f = f ∧ Flatness.curvature h = Complex.I • hessian f :=
  potential_of_integral_zero G L h e

example (k : L.data.Metric) (e : Hodge.integral G (L.data.asBase (h.chernReal ⊤)) = 0) :
    Hodge.integral G (L.data.asBase (k.chernReal ⊤)) = 0 :=
  integral_of_flat G L k ((unitary_iff_integral_zero G L h).mpr e)

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.scalar_anti
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.single_density
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.omega_value
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.volumeForm
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.scalar_volumeForm
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.cycle_condition
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.cycle
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.carried
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.evaluate
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.stokes_anti
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.eval_volume
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.eval_ne_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.traceMap
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.trace_class
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.trace_surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.trace_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.exact_of_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.scalar_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.value_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.stokes_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.zero_of_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.evaluate_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.integral_of_flat
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.potential_of_integral_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.unitary_iff_integral_zero

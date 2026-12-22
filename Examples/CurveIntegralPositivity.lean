import ANNS.ChapterIII.CurveIntegralPositivity

noncomputable section
open TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Dolbeault.ScalarForms
open Dolbeault.ScalarForms.Smooth HodgeVolume MeasureTheory
open AnalyticGeometry.Potentials.FlatLines CurveIntegration

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {b : A.Pure 1}
    (G : Fundamental.Metric b)

variable (L : HolBundle.Object A 1) (h k : L.data.Metric)

example (x : X) (hp : h.IsPositive) :
    0 < (Hodge.value G (L.data.asBase (h.chernReal ⊤)) x).re :=
  value_pos G L h hp x

example [Nonempty X] (hp : h.IsPositive) :
    0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re :=
  integral_pos G L h hp

example : Hodge.integral G (L.data.asBase (h.chernReal ⊤)) =
    Hodge.integral G (L.data.asBase (k.chernReal ⊤)) :=
  integral_independent G L h k

example (f : Sections A ⊤ 0 0) (a : L.data.Display)
    {x : X} (hx : x ∈ a.base) :
    (correct L h f).weight a x = Flatness.adjusted h a f x :=
  correct_weight L h f a hx

example (f : Sections A ⊤ 0 0) {t : ℝ} (ht : 0 < t) (hr : bar f = f)
    (he : Flatness.curvature h - (t : ℂ) • volumeForm G = Complex.I • hessian f) :
    (correct L h f).IsPositive :=
  corrected_positive G L h ht hr he

variable [ConnectedSpace X]

example (w : Sections A ⊤ 1 1) (hr : bar w = w)
    (hp : 0 < (evaluate G w).re) :
    ∃ t : ℝ, 0 < t ∧ ∃ f : Sections A ⊤ 0 0,
      bar f = f ∧ w - (t : ℂ) • volumeForm G = Complex.I • hessian f :=
  positive_residual G w hr hp

example (hp : 0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re) :
    ∃ g : L.data.Metric, g.IsPositive :=
  positive_of_integral G L h hp

example : (∃ g : L.data.Metric, g.IsPositive) ↔
    0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re :=
  positive_iff_integral G L h

example [SecondCountableTopology X] (hp : ∃ g : L.data.Metric, g.IsPositive) :
    ¬ HasFlatStructure L := by
  intro hflat
  have hp' := (positive_iff_integral G L h).mp hp
  rw [(unitary_iff_integral_zero G L h).mp hflat,Complex.zero_re] at hp'
  exact lt_irrefl 0 hp'

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.omega_coeff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.volume_real
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_residual
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correction
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correction_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correct
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correct_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correct_field
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.correct_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.corrected_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_of_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.value_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.integrable_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.integral_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.integral_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_iff_integral

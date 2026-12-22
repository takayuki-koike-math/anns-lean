import ANNS.ChapterIII.CurveGeometricIntersection

noncomputable section

open Set CategoryTheory ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry Integration Integration.Source Intersection
open CurveMass DivisorMetric HolBundle HolBundle.Presentation
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X] {A : Atlas X}
    {Z : Set A.object.space} (a : A.Pure 2) (c : Curve A.object Z)
    (L : HolBundle.Object A 1) (g : L.data.Metric)

/-- The integral with auxiliary choices can be used directly as an integer. -/
example (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    (χ : Cutoff A.manifold (chartDim a) Z) :
    ∃ m : ℤ,curveCurrent c a C K
      (Cut A.manifold (chartDim a) C K χ (curvatureForm a C L g)) = (m : ℂ) :=
  ⟨_,formula_198 c a C K L g χ⟩

/-- Evaluate by normalization with no separate resolution or orientation argument. -/
example :
    integral198 c a L g =
      ∑ P ∈ indices c A.manifold,
        (onComponent c a (sources c A.manifold (A.pure_iff.mpr a)) P).actual L g :=
  formula_199_actual c a L g _

example (D E : Cycle A.object) :
    divisorPair A.manifold (A.pure_iff.mpr a) D E.val =
      divisorPair A.manifold (A.pure_iff.mpr a) E D.val :=
  divisorPair_symm a D E

example (D : Weil.Divisor A.object)
    (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X) :
    ∃! T,RepresentsDivisor D a C K T :=
  lemma_2_139_surface D a C K (by decide)

example [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {b : A.Pure 1} (G : Fundamental.Metric b) (m : ℤ) :
    ∃ M : HolBundle.Object A 1,∀ h : M.data.Metric,
      Hodge.integral G (M.data.asBase (h.chernReal ⊤)) = (m:ℂ) :=
  Picard.Curve.integral_onto b G m

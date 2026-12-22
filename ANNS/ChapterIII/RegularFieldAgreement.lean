module

public import ANNS.ChapterIII.RegularTestAgreement

/-! # ANNS III.2.96. Test forms agreeing on the subset give the same integral. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
variable {C' : Centers h a} {K' : CompactExhaustion R.space}
    (f : Test h a C K (p*2)) (g : Test h a C' K' (p*2))

theorem localForm_eq {d : ℕ} {u : Form h a C d} {v : Form h a C' d}
    {x q : R.space} (hx : x ∈ (a.coord q).source)
    (he : field h a C u x = field h a C' v x) :
    localForm h a C u q (a.coord q x) = localForm h a C' v q (a.coord q x) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have he' : scalarForm C u ((a.coord q).symm (a.coord q x)) =
      scalarForm C' v ((a.coord q).symm (a.coord q x)) := by
    rw [(a.coord q).left_inv hx]
    exact he
  unfold localForm coordinate
  rw [he']

variable {h a C K f g}

theorem IsRegularIntegral.field_agree {T : StrongDual ℂ (Test h a C K (p*2))}
    {U : StrongDual ℂ (Test h a C' K' (p*2))}
    (ht : IsRegularIntegral h a C K A p T) (hu : IsRegularIntegral h a C' K' A p U)
    (he : ∀ x ∈ regularPart R A, field h a C f.val x = field h a C' g.val x) :
    T f = U g :=
  ht.agree hu fun x hx => localForm_eq h a C (a.mem x) (he x hx)

theorem IsRegularIntegral.on_set {T : StrongDual ℂ (Test h a C K (p*2))}
    {U : StrongDual ℂ (Test h a C' K' (p*2))}
    (ht : IsRegularIntegral h a C K A p T) (hu : IsRegularIntegral h a C' K' A p U)
    (he : ∀ x ∈ A, field h a C f.val x = field h a C' g.val x) :
    T f = U g := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  refine ht.field_agree hu fun x hx => he x ?_
  obtain ⟨z,_,rfl⟩ := hx
  exact (support_vanishing ha).le z.property

end ANNS.ChapterIII.RegularIntegration

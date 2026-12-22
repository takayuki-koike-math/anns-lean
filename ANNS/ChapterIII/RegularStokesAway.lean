module

public import ANNS.ChapterIII.RegularStokes

/-! # ANNS III.2.96. The boundary of the integral is supported on the singular locus. -/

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

/-- The form vanishes on a neighborhood of each singular point in A.
It suffices to test its values on A. -/
def Away (A : Set R.space) (f : Test h a C K k) : Prop :=
  ∀ y ∈ singularPart R A, ∀ᶠ x in 𝓝[A] y, field h a C f.val x = 0

namespace Param

include ha in
theorem compact_on_regular (f : Test h a C K k) (hf : Away h a C K A f) :
    ∃ L : Compacts s.domain.space, ∀ x ∉ L, field h a C f.val (s.project x) = 0 := by
  let := h.hausdorff
  let D := {x : R.space | x ∈ A ∧ field h a C f.val x ≠ 0}
  have hd : D ⊆ (carrier h a C K f : Set R.space) ∩ A :=
    fun x hx => ⟨Classical.byContradiction fun he => hx.2 (field_zero h a C K f he),hx.1⟩
  have hk : IsCompact ((carrier h a C K f : Set R.space) ∩ A) :=
    (carrier h a C K f).isCompact.inter_right (analytic_closed ha)
  have hl := closure_minimal hd hk.isClosed
  have he : closure D ⊆ Set.range s.project := by
    rw [show Set.range s.project = regularPart R A from s.image]
    intro y hy
    by_contra hn
    have hs : y ∈ singularPart R A := (parts ha).ge ⟨(hl hy).2,hn⟩
    have h0 := eventually_nhdsWithin_iff.mp (hf y hs)
    obtain ⟨x,hx,hx'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually h0).exists
    exact hx.2 (hx' hx.1)
  have hc : IsCompact (s.project ⁻¹' closure D) := by
    apply (show Topology.IsEmbedding s.project from s.embedding).isCompact_iff.mpr
    rw [image_preimage_eq_of_subset he]
    exact hk.of_isClosed_subset isClosed_closure hl
  refine ⟨⟨_,hc⟩, fun x hx => ?_⟩
  by_contra hn
  exact hx (subset_closure (show s.project x ∈ D from ⟨s.mem_set ha x,hn⟩))

variable (b : s.smooth.chart.atlas.Pure p.succ)
    (hp : ∀ z, localDim (subspace R A) z = p.succ)

theorem stokes_away (f : Test h a C K (prior p)) (hf : Away h a C K A f) :
    s.current h a b C K ha hp (differential h a C K f) = 0 := by
  obtain ⟨L,hl⟩ := s.compact_on_regular h a C K ha f hf
  exact s.stokes_compact h a C K ha b hp f L hl

end Param

theorem closed_of_zero {T : StrongDual ℂ (Test h a C K (k+1))}
    (ht : ∀ f, T (differential h a C K f) = 0) : Closed h a C K (k+1) T := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  intro d
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply]
  change _ * T (differential h a C K f) = 0
  rw [ht,mul_zero]

end ANNS.ChapterIII.RegularIntegration


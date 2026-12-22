module

public import ANNS.ChapterIII.RegularSliceComponent

/-! # ANNS III.2.99. The slicing formula directly from (172), including the absolute convergence needed for summation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3540000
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
open ANNS.ChapterIII.Slicing (row SumIntegral reindex)
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Horizontal horizontal horizontal_eval base)
namespace Param

variable (P : Division (coord b)) (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f) (i : P.Index)

include hf P in
theorem window_slices :
    SumIntegral volume
      (row (s.window h a q) (base L ∘ s.inChart h a q) (ψ ∘ s.inChart h a q))
      (s.current h a b C K ha hp f) := by
  have hI := s.rowAt_integrals h a b C K P q L ψ hf
  obtain ⟨hs,he⟩ := s.computes h a b C K P ha hp f
  apply (fiber_integral (G := s.rowAt h a b P q L ψ)
    (fun i => (hI i).1) (fun i => (hI i).2) he hs).congr
  exact ae_of_all _ fun y => funext (s.rowAt_sum h a b P q L ψ y)

include hf in
theorem slices :
    SumIntegral volume
      (row (regularPart R A ∩ (a.coord q).source) (base L ∘ a.coord q) (ψ ∘ a.coord q))
      (s.current h a b C K ha hp f) := by
  apply reindex (s.window_slices h a b C K ha hp (s.division b) q L ψ hf) s.project
  · exact s.inj.injOn
  · exact fun x hx => ⟨s.mem x,hx⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  rintro y ⟨hy,hq⟩ _
  obtain ⟨x,rfl⟩ := s.image.ge hy
  exact ⟨x,hq,rfl⟩

end Param

variable (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f)

include hf in
theorem slices_formula :
    SumIntegral volume
      (row (regularPart R A ∩ (a.coord q).source) (base L ∘ a.coord q) (ψ ∘ a.coord q))
      (integral h a C K ha hp f) :=
  (regularParam (example_2_31_i h) ha).slices h a
    (regular_pure (example_2_31_i h) ha hp) C K ha hp q L ψ hf

variable {h a C K q L ψ}

include hf in
theorem IsRegularIntegral.slices {T : StrongDual ℂ (Test h a C K (p*2))}
    (ht : IsRegularIntegral h a C K A p T) :
    SumIntegral volume
      (row (regularPart R A ∩ (a.coord q).source) (base L ∘ a.coord q) (ψ ∘ a.coord q))
      (T f) := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  rw [ht.eq_integral ha hp]
  exact slices_formula h a C K ha hp q L ψ hf

end ANNS.ChapterIII.RegularIntegration

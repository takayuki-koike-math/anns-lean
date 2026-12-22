module

public import ANNS.ChapterIII.RegularProjectedNull

/-! # ANNS III.2.99. Almost all slices avoid the singular set and any prescribed thin analytic subset. -/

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
open Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
open scoped ENNReal NNReal
open MeasureTheory.Measure
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Transverse base)
variable (q : R.space) (L : H n →L[ℂ] H p)
variable (r : T ⟶ R) {E : Set T.space}

theorem avoiding_values (ht : IsComplexSpace T)
    (hd : ∀ x, localDim T x ≤ p) (he : AnalyticSubset T E) (hc : Dense Eᶜ) :
    ∀ᵐ t ∂(volume : Measure (Model p)), ∀ x ∈ E, r.val.base x ∈ (a.coord q).source →
      base L (a.coord q (r.val.base x)) ≠ t := by
  refine ae_iff.mpr (measure_mono_null ?_ (projected_exception h a q L r ht hd he hc))
  intro y hy
  by_contra ho
  exact hy fun z hz hs he => ho ⟨_,⟨_,⟨⟨z,hz,rfl⟩,hs⟩,rfl⟩,he⟩

include ha in
theorem dense_pullback (hd : closure (A \ B) = A) :
    Dense ((vanishing R A).inclusionMap.val.base ⁻¹' B)ᶜ := by
  let r := (vanishing R A).inclusionMap
  have he : Topology.IsEmbedding r.val.base := (vanishing R A).inclusion_closed.isEmbedding
  have hr : range r.val.base = A :=
    (vanishing R A).inclusion_range.trans (support_vanishing ha)
  have hs : A \ B ⊆ r.val.base '' (r.val.base ⁻¹' B)ᶜ := by
    rintro x ⟨hx,hb⟩
    obtain ⟨z,rfl⟩ := hr.ge hx
    exact ⟨z,hb,rfl⟩
  intro x
  rw [he.closure_eq_preimage_closure_image]
  exact closure_mono hs (hd.ge (hr.le (mem_range_self x)))

include ha hp in
theorem regular_values_ae (hb : AnalyticSubset R B) (hd : closure (A \ B) = A) :
    ∀ᵐ t ∂(volume : Measure (Model p)), ∀ x ∈ A ∩ (a.coord q).source, base L (a.coord q x) = t →
      x ∈ regularPart R A ∧ x ∉ B := by
  let r := (vanishing R A).inclusionMap
  obtain ⟨_,ht,hr,_⟩ := canonical (example_2_31_i h) ha
  have hj : range r.val.base = A :=
    (vanishing R A).inclusion_range.trans (support_vanishing ha)
  have h1 := avoiding_values h a q L r ht (fun z => (hp z).le)
    (SingularLocus.analytic ht) (dense_outside ht hr)
  have h2 := avoiding_values h a q L r ht (fun z => (hp z).le)
    (analytic_preimage hb r) (dense_pullback ha hd)
  filter_upwards [h1,h2] with t ht₁ ht₂ x hx he
  obtain ⟨z,rfl⟩ := hj.ge hx.1
  exact ⟨⟨z,not_not.mp (fun hz => ht₁ z hz hx.2 he),rfl⟩,fun hz => ht₂ z hz hx.2 he⟩

end ANNS.ChapterIII.RegularIntegration

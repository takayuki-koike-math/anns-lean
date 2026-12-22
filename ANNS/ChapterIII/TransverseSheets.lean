module

public import ANNS.ChapterIII.AvoidAnalytic
public import ANNS.ChapterIII.FiberRegularValues

/-! # ANNS III.2.99. Generic transverse slices avoid the exceptional and singular loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open Slicing

variable (q : R.space) (L : H n →L[ℂ] H p)

/-- A local parametrization into A whose projection has full rank.
Only this direction of the implicit function theorem is needed. -/
def Transverse (A : Set R.space) (x : R.space) : Prop :=
  ∃ (u : H p) (G : H p → H n), AnalyticAt ℂ G u ∧ G u = a.coord q x ∧
    (∀ᶠ v in 𝓝 u,∃ r ∈ A ∩ (a.coord q).source,a.coord q r = G v) ∧
    LinearMap.det (L.comp (fderiv ℂ G u)).toLinearMap ≠ 0

theorem transverse_of_det (ha : AnalyticSubset R A) (y : s.domain.space)
    {z : Model p} (hz : z ∈ s.patch h a b q y)
    (hd : (fderiv ℝ (s.projection h a b q L y) z).det ≠ 0) :
    Transverse h a q L A (s.project ((coord b y).symm z)) := by
  refine ⟨Atlas.Paired.join p z,s.viewC h a b y q,
    s.view_analytic h a b y q hz.1 hz.2,rfl,?_,?_⟩
  · have hu := s.proper.continuous.continuousAt.comp ((b.coord y).continuousAt_symm hz.1.2)
    filter_upwards [hu.preimage_mem_nhds ((a.coord q).open_source.mem_nhds hz.2)] with v hv
    exact ⟨_,⟨(s.image ha).le (mem_range_self ((b.coord y).symm v)),hv⟩,rfl⟩
  rw [s.projection_det h a b q L y hz] at hd
  exact fun e ↦ hd (by rw [e,map_zero])

theorem transverse_sheet (ha : AnalyticSubset R A) (hb : AnalyticSubset R B)
    (hd : closure (A \ B) = A) (y : s.domain.space) :
    ∀ᵐ t ∂(volume : Measure (Model p)),∀ z ∈ s.patch h a b q y,s.projection h a b q L y z = t →
      let x := s.project ((coord b y).symm z)
      x ∈ regularPart R A ∧ x ∉ B ∧ Transverse h a q L A x := by
  have H := regular_values volume (s := s.patch h a b q y)
    (F := s.projection h a b q L y)
    (P := fun z ↦ (coord b y).symm z ∈ s.good ∧ s.project ((coord b y).symm z) ∉ B)
    (fun _ hz ↦ s.projection_smooth h a b q L y hz)
    (((s.paired_ae b y).and (s.proper_ae b ha hb hd y)).mono
      fun _ he hz ↦ ⟨he.1 hz.1,he.2 hz.1⟩)
  filter_upwards [H] with t ht z hz e
  obtain ⟨⟨hr,he⟩,hk⟩ := ht z hz e
  exact ⟨s.good_iff.mp hr,he,s.transverse_of_det h a b q L ha y hz hk⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

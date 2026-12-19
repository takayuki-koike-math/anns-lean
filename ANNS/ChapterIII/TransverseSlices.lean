module

public import ANNS.ChapterIII.TransverseSheets

/-! # ANNS III.2.99. Almost every fiber is transverse at every point it meets in an analytic subset -/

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

include b in
theorem transverse_ae (ha : AnalyticSubset R A) (hb : AnalyticSubset R B)
    (hd : closure (A \ B) = A) :
    ∀ᵐ t ∂(volume : Measure (Model p)),∀ x ∈ A ∩ (a.coord q).source,base L (a.coord q x) = t →
      x ∈ regularPart R A ∧ x ∉ B ∧ Transverse h a q L A x := by
  let := s.smooth.countable
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y ↦ (coord b y).source) (fun y ↦ (coord b y).open_source)
  let := hI.to_subtype
  filter_upwards [ae_all_iff.mpr (fun y : I ↦ s.transverse_sheet h a b q L ha hb hd y.val)]
    with t ht x hx ht'
  obtain ⟨r,rfl⟩ := (s.image ha).ge hx.1
  have hr : r ∈ ⋃ y ∈ I,(coord b y).source :=
    he.ge (mem_iUnion.mpr ⟨r,Atlas.Paired.mem b _⟩)
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp hr
  have hm' := (coord b y).left_inv hm
  have hz : coord b y r ∈ s.patch h a b q y :=
    ⟨(coord b y).map_source hm,by rw [hm'];exact hx.2⟩
  have hh : s.projection h a b q L y (coord b y r) = t := by
    change base L (a.coord q (s.project ((coord b y).symm (coord b y r)))) = _
    rwa [hm']
  simpa only [hm'] using ht ⟨y,hy⟩ _ hz hh

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

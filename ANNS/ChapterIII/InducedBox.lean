module

public import ANNS.ChapterIII.InducedWindow

/-! # ANNS III.2.100. Compact coordinate pieces on the proper source and the complex differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

variable (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

def boxOver : Set (Model p) :=
  coord b y '' ((s.overWindow h a q W : Set s.domain.space) ∩ tsupport w)

theorem box_compact (hw : tsupport w ⊆ (coord b y).source) :
    IsCompact (s.boxOver h a b q W y w) :=
  ((s.overWindow h a q W).isCompact.inter_right (isClosed_tsupport _)).image_of_continuousOn
    ((coord b y).continuousOn.mono (inter_subset_right.trans hw))

theorem box_patch (hw : tsupport w ⊆ (coord b y).source) :
    s.boxOver h a b q W y w ⊆ s.patch h a b q y := by
  rintro _ ⟨x,⟨ht,hs⟩,rfl⟩
  refine ⟨(coord b y).map_source (hw hs),?_⟩
  rw [(coord b y).left_inv (hw hs)]
  exact (s.over_source h a q W ht).1

theorem box_maps (hw : tsupport w ⊆ (coord b y).source) :
    MapsTo (s.view h a b y q) (s.boxOver h a b q W y w) U := by
  rintro _ ⟨x,⟨ht,hs⟩,rfl⟩
  change a.coord q (s.project ((coord b y).symm (coord b y x))) ∈ U
  rw [(coord b y).left_inv (hw hs)]
  exact (s.over_source h a q W ht).2

def plane (z : Model p) : H p →L[ℂ] H n :=
  fderiv ℂ (s.viewC h a b y q) (Atlas.Paired.join p z)

theorem plane_continuous : ContinuousOn (s.plane h a b q y) (s.patch h a b q y) := by
  intro z hz
  have hc := (s.view_analytic h a b y q hz.1 hz.2).fderiv.continuousAt
  exact (hc.comp (Atlas.Paired.join p).continuous.continuousAt).continuousWithinAt

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

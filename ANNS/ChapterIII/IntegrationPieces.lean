module

public import ANNS.ChapterIII.InducedBox

/-! # ANNS III.2.100. The finite family is obtained from any nonnegative partition on the proper source -/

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

def piece (hw : tsupport w ⊆ (coord b y).source) (hc : Continuous w)
    (hn : ∀ x,0 ≤ w x) : Piece p n where
  box := s.boxOver h a b q W y w
  compact := s.box_compact h a b q W y w hw
  F := s.view h a b y q
  L := s.plane h a b q y
  w := w ∘ (coord b y).symm
  point := fun _ hz ↦
    let ht := s.box_patch h a b q W y w hw hz
    (s.view_diff h a b y q ht.1 ht.2).continuousAt.continuousWithinAt
  frame := (s.plane_continuous h a b q y).mono (s.box_patch h a b q W y w hw)
  weight := hc.comp_continuousOn ((coord b y).continuousOn_symm.mono
    (fun _ hz ↦ (s.box_patch h a b q W y w hw hz).1))
  nonneg := fun _ _ ↦ hn _

variable (P : s.Weights b (s.overWindow h a q W))
    (hP : letI := charted b; ∀ i x, 0 ≤ P.weight i x)

def family : Family p n := by
  let := charted b
  exact ⟨P.Index,inferInstance,fun i ↦ s.piece h a b q W (P.chart i) (P.weight i)
    (P.subordinate i) (P.weight i).property.continuous (hP i)⟩

theorem family_inside : (s.family h a b q W P hP).Inside U := by
  let := charted b
  intro i
  exact s.box_maps h a b q W (P.chart i) (P.weight i) (P.subordinate i)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

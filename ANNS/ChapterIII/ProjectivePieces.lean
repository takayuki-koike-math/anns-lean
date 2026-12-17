module

public import ANNS.ChapterIII.ChartIntegrability
public import ANNS.ChapterIII.SectionCutoff
public import ANNS.ChapterIII.ClutchingAdditive

/-! # ANNS III.2.25. Support of the two pieces in the radius-two discs -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open MeasureTheory

open Bidegree Bidegree.WithFrame Presentation
set_option maxRecDepth 4096

open LineDegree

def partition : tangent.data.Cutoffs (X := Line) W :=
  Classical.choice (tangent.data.cutoffs (X := Line) W total_W)

theorem support_piece (v : Forms k) (i : Fin 2) :
    HasCompactSupport (fun z : ℂ ↦ view k (partition.piece v i) i (lineHomeo z)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  apply hz
  dsimp only
  rw [view_at]
  exact partition.piece_zero v i (tangentChart i) (mem_display i z) (fun hm ↦
    (not_lt_of_ge h.le) ((Annuli.inside (i := i) z).mp hm))

theorem piece_integrable (v : Forms k) (i j : Fin 2) :
    Integrable (chartDensity (view k (partition.piece v j) i)) :=
  consistent_integrable (view_consistent _) ((continuous_area _ j).integrable_of_hasCompactSupport
    ((support_piece v j).comp_left (g := area) (map_zero _))) i

theorem density_add (v w : Forms k) (i : Fin 2) :
    chartDensity (view k (v + w) i) = chartDensity (view k v i) + chartDensity (view k w i) := by
  funext z
  simp only [chartDensity,map_add,Pi.add_apply]

theorem view_integrable (v : Forms k) (i : Fin 2) :
    Integrable (chartDensity (view k v i)) := by
  have h := (piece_integrable v i 0).add (piece_integrable v i 1)
  rwa [← density_add,partition.pieces] at h

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry

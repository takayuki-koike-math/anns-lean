module

public import Oka.AnalyticSpaceCotangent
public import Oka.AnalyticSpaceCoordinatesAffine

/-! The affine cotangent dimension is bounded by the cardinality of the coordinate system. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open IsLocalRing SteinFactor

namespace Coordinates

theorem axes_generate (p : affine I) :
    Ideal.span (Set.range fun i => (show (space I).LocalRing p from axis p i) - (space I).scalarAt p (p.val i)) =
      maximalIdeal ((space I).LocalRing p) := by
  let J := Ideal.span (Set.range fun i => (show (space I).LocalRing p from axis p i) - (space I).scalarAt p (p.val i))
  have l : J ≤ maximalIdeal ((space I).LocalRing p) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (maximal_iff (X := space I) p _).mpr
    rw [map_sub,axis_value,residue_scalar,sub_self]
  refine le_antisymm l ?_
  intro s h
  obtain ⟨z,e⟩ := generate p s
  change s - (space I).scalarAt p z ∈ J at e
  have a := (maximal_iff (X := space I) p s).mp h
  have b := (maximal_iff (X := space I) p _).mp (l e)
  rw [map_sub,a,residue_scalar,sub_eq_zero] at b
  rw [← b,map_zero,sub_zero] at e
  exact e

theorem dimension_le (p : affine I) :
    embeddingDimension (X := space I) p ≤ Fintype.card I := by
  unfold embeddingDimension
  rw [← axes_generate]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
    (by rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp))

end Coordinates
end Oka.Grauert.AnalyticSpace

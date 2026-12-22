module

public import ANNS.ChapterIII.RemmertCharts
public import Oka.ConvexCompact
public import Oka.Remmert

/-! # ANNS III.2.184. The direct image as an analytic space, without a reducedness hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

open Set Filter
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer Oka.Stein
open scoped Topology
variable {X Y Z : AnalyticSpace} {I : Type} [Fintype I]
variable {p : X} {U : Opens X} {L : Set X}
variable (H : Forster.HolomorphicallyConvex X)

/-- This model has the full direct image as its structure sheaf. -/
def target (H : Forster.HolomorphicallyConvex X) : AnalyticSpace :=
  let _ := Convexity.locally_compact (reduced_convex H)
  let _ := Convexity.countable (reduced_convex H)
  Evaluated.Covered.space (Y := base X) (cover H)

def projection (H : Forster.HolomorphicallyConvex X) : X ⟶ target H :=
  ofValues (pointMap X) (𝟙 (sheaf X)) (fun P s x => first_values H P s x) (fun _ => rfl)

theorem is_projection : SteinProjection (projection H) where
  proper := Convexity.proper (reduced_convex H)
  structure_iso := inferInstanceAs (IsIso (𝟙 (sheaf X)))

include H in
/-- The reduced quotient and the new target agree on points. A compact
    subset whose inverse image is analytic has finite image in the former. -/
theorem image_finite {K : Set (base X)} (c : IsCompact K)
    (d : Stein.AnalyticSubset X.A (pointMap X ⁻¹' K)) : K.Finite := by
  let b := reduced_convex H
  let _ := Convexity.locally_compact b
  let _ := Convexity.countable b
  have u := Grauert.remmert (Convexity.projection b X.atlas)
    X.atlas (Convexity.atlas b X.atlas) (Convexity.proper b) d
  have eq : pointMap X '' (pointMap X ⁻¹' K) = K :=
    image_preimage_eq _ (Convexity.quotient X.A).surjective
  exact Convexity.finite_compact (Convexity.atlas b X.atlas) (Convexity.stein b X.atlas) c
    ((congrArg (Stein.AnalyticSubset (Convexity.functions b X.atlas)) eq).mp u)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel


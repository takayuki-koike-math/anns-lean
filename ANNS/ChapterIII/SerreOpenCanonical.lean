module

public import ANNS.ChapterIII.SerreOpenCharts
public import ANNS.ChapterIII.SerreOpenFrames
public import ANNS.ChapterIII.SerreClopen
public import ANNS.ChapterIII.CanonicalSheaf

/-! # ANNS III.2.121. Equality of the two transition matrices of the canonical line on an open set -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

namespace OnOpen
open Tangent RankDescent
open InternalHom (space)
variable (b : A.Pure n) (U : Opens X)

theorem coefficient (p q : X) {D : Opens X} (hp : D ≤ window b p)
    (hq : D ≤ window b q) (z : D) :
    GeometricDescent.atPoint A.functions z
      ((((canonical b).data.frames.e p).change ((canonical b).data.frames.e q) hp hq).val 0 0) =
      (Jacobian.hol ((b.coord p).symm.trans (b.coord q)) (b.coord p z.val)).det := by
  have he := canonical_cech b p q hp hq z
  rw [Line.cech_coordinate, RankDescent.Frames.transition_g] at he
  exact he

abbrev inverseWindow (p : U) :
    window (Atlas.open_pure b U) p ≤ OpenRank.inside (X := space A.functions) U (window b p.val) :=
  fun _ hz ↦ image b U hz

def sourceFrame (p : U) :
    Triv ((Varying.onOpen A U).obj (canonical b).sheaf)
      (window (Atlas.open_pure b U) p) 1 :=
  (OpenRank.chart (X := space A.functions) (W := U)
    (G := (A.openAtlas U).functions.sheaf) (matching A U)
    ((canonical b).data.frames.e p.val)).restrict (inverseWindow b U p)

theorem sourceEntry (p q : U) {D : Opens U}
    (hp : D ≤ window (Atlas.open_pure b U) p)
    (hq : D ≤ window (Atlas.open_pure b U) q) (z : D) :
    GeometricDescent.atPoint (A.openAtlas U).functions z
      (((sourceFrame b U p).change (sourceFrame b U q) hp hq).val 0 0) =
      (Jacobian.hol ((b.coord p.val).symm.trans (b.coord q.val)) (b.coord p.val z.val.val)).det := by
  let u := hp.trans (inverseWindow b U p)
  let v := hq.trans (inverseWindow b U q)
  have he := chart_change (X := space A.functions) (W := U)
    (G := (A.openAtlas U).functions.sheaf) (matching A U) ((canonical b).data.frames.e p.val)
    ((canonical b).data.frames.e q.val) u v 0 0
  refine (congrArg (GeometricDescent.atPoint (A.openAtlas U).functions z) he).trans ?_
  exact coefficient b p.val q.val 
    (D := OpenRank.out (X := space A.functions) (W := U) D)
    (OpenRank.out_le (X := space A.functions) (W := U) (P := D) (U := window b p.val) u)
    (OpenRank.out_le (X := space A.functions) (W := U) (P := D) (U := window b q.val) v)
    ⟨z.val.val,⟨z.val,z.property,rfl⟩⟩

end OnOpen

end Serre

end ANNS.ChapterIII.ComplexGeometry

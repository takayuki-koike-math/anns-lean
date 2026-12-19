module

public import ANNS.ChapterIII.SerreRankPieces
public import ANNS.ChapterII.OpenRankCombine
public import Oka.ClosedSupportOpens
public import Oka.FiniteComparisonLinear

/-! # ANNS III.2.121. Cohomology of the extension from a clopen set with its holomorphic functions -/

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

open InternalHom (space)
open Oka.Transfer Oka.Grauert

abbrev matching (A : Atlas X) (U : Opens X) :=
  GeometricDescent.Locus.coefficients (B := A.functions)
    (C := (A.openAtlas U).functions) (Varying.compatible A U)

abbrev extend (A : Atlas X) (U : Opens X) :
    Coefficients (A.openAtlas U) ⥤ Coefficients A :=
  OpenRank.extend (X := space A.functions) (W := U)
    (G := (A.openAtlas U).functions.sheaf) (matching A U)

abbrev inclusion (A : Atlas X) (U : Opens X) : TopCat.of U ⟶ TopCat.of X :=
  OpenRank.inclusion (X := space A.functions) (W := U) (A.openAtlas U).functions.sheaf

abbrev send (A : Atlas X) (U : Opens X) :=
  OpenRank.sendRing (X := space A.functions) (W := U)
    (G := (A.openAtlas U).functions.sheaf) (matching A U)

theorem scalar_open (A : Atlas X) (U : Opens X) :
    (pull (f := inclusion A U) (send A U) ⊤).comp A.object.scalar =
      (A.openAtlas U).object.scalar := by
  ext z
  rfl

variable [T2Space X] (U : Opens X) (hu : IsClosed (U : Set X))
    (F : Coefficients (A.openAtlas U))

def onClopen (hu : IsClosed (U : Set X)) (q : ℕ) :
    Group A ((extend A U).obj F) q ≃ₗ[ℂ] Group (A.openAtlas U) F q := by
  have hc : Topology.IsClosedEmbedding (inclusion A U) := hu.isClosedEmbedding_subtypeVal
  let z := FiniteComparison.linear (f := inclusion A U) (send A U) F
    (ClosedSupport.finite (f := inclusion A U) hc) A.object.scalar q
  let t := CartanSerre.linearComparison F (A.openAtlas U).object.scalar q
  let w := CartanSerre.linearComparison ((extend A U).obj F) A.object.scalar q
  exact w.trans (z.symm.trans t.symm)

end Serre

end ANNS.ChapterIII.ComplexGeometry

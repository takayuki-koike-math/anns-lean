module

public import ANNS.ChapterIII.SerreOpenCanonical
public import ANNS.ChapterIII.SerreHomOpenIso
public import ANNS.ChapterII.InternalHomTensorIso

/-! # ANNS III.2.121. Restriction of the canonical line and the dual twist -/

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

theorem sameTransition (p q : U) {D : Opens U}
    (hp : D ≤ window (Atlas.open_pure b U) p)
    (hq : D ≤ window (Atlas.open_pure b U) q) :
    (sourceFrame b U p).change (sourceFrame b U q) hp hq =
      ((canonical (Atlas.open_pure b U)).data.frames.e p).change
        ((canonical (Atlas.open_pure b U)).data.frames.e q) hp hq := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  apply Subtype.ext
  funext z
  exact (sourceEntry b U p q hp hq z).trans
    ((congrArg Matrix.det (jacobian b U p q z.val (hp z.property))).symm.trans
      (coefficient (Atlas.open_pure b U) p q hp hq z).symm)

def canonicalLine :
    (Varying.onOpen A U).obj (canonical b).sheaf ≅
      (canonical (Atlas.open_pure b U)).sheaf :=
  align (canonical (Atlas.open_pure b U)).data.frames (sourceFrame b U)
    (fun p q _ ↦ sameTransition b U p q)

def topForms : (Varying.onOpen A U).obj (omega b n) ≅ omega (Atlas.open_pure b U) n :=
  (Varying.onOpen A U).mapIso (canonicalIso b).symm ≪≫ canonicalLine b U ≪≫
    canonicalIso (Atlas.open_pure b U)

variable {M : Coefficients A}

def dualTwist (h : Modules.FiniteLocallyFree M) :
    (Varying.onOpen A U).obj (twist b M) ≅
      twist (Atlas.open_pure b U) ((Varying.onOpen A U).obj M) :=
  (Varying.onOpen A U).mapIso
    ((InternalHom.proposition_3_108_tensor h).app (omega b n)) ≪≫
  homIso (X := space A.functions) (W := U) (G := (A.openAtlas U).functions.sheaf)
    (matching A U) M (omega b n) ≪≫
  (InternalHom.functor ((Varying.onOpen A U).obj M)).mapIso (topForms b U) ≪≫
  ((InternalHom.proposition_3_108_tensor
    (OpenRank.finite_restrict (X := space A.functions) (W := U)
      (G := (A.openAtlas U).functions.sheaf) (matching A U) h)).app
    (omega (Atlas.open_pure b U) n)).symm

end OnOpen

end Serre

end ANNS.ChapterIII.ComplexGeometry

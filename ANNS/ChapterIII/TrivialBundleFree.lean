module

public import ANNS.ChapterIII.TrivialLineSheaf
public import ANNS.ChapterIII.FreeRestriction
public import ANNS.ChapterIII.FrameSections
public import ANNS.ChapterII.InternalHomRestricted

/-! # ANNS III.2.14. A global holomorphic frame identifies the section sheaf with a free module -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

open InternalHom (globals localHom under)
variable {S : RingedSpace.{0}} {M N : Modules.Mod S}

/-- Undo restriction to the top open without changing coordinates. -/
def fromTop (e : M.over ⊤ ≅ N.over ⊤) : M ≅ N where
  hom := (globals M N).symm (localHom _ _ _ e.hom)
  inv := (globals N M).symm (localHom _ _ _ e.inv)
  hom_inv_id := by
    ext U x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f ↦ SheafOfModules.Hom.val f |>.app
        (Opposite.op (under (X := S) (show U.unop ≤ ⊤ from le_top)))) e.hom_inv_id) x
  inv_hom_id := by
    ext U x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f ↦ SheafOfModules.Hom.val f |>.app
        (Opposite.op (under (X := S) (show U.unop ≤ ⊤ from le_top)))) e.inv_hom_id) x

def freeOfGlobal {I : Type} [Finite I] (e : InternalHom.Chart M ⊤ I) :
    M ≅ SheafOfModules.free I :=
  fromTop (e.localBasis ≪≫ Coherence.freeOverIso (Modules.ring S) ⊤ I)

def example_2_14_trivial (A : Atlas X) (r : ℕ) :
    (ProductBundle.bundle A r).sheaf ≅ SheafOfModules.free (Fin r) :=
  freeOfGlobal (S := space A.functions) ((ProductBundle.bundle A r).basis ()).chart

def Presentation.Frame.free {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)] {P : Presentation A V r} (e : P.Frame ⊤) :
    P.sheaf ≅ SheafOfModules.free (Fin r) :=
  freeOfGlobal (S := space A.functions) e.basisChart.chart

end HolBundle


end ANNS.ChapterIII.ComplexGeometry

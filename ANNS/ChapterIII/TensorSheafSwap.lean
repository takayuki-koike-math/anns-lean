module

public import ANNS.ChapterII.RankDescentTensorSection

/-! # ANNS III.2.12–14. Interchanging the two factors of the sheaf tensor product. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U : Opens S}

def swap (M N : Modules.Mod S) :
    (Modules.tensor N).obj M ≅ (Modules.tensor M).obj N :=
  (sheafify S).mapIso (β_ ((underlying S).obj M) ((underlying S).obj N))

theorem swap_pure (u : sec M U) (v : sec N U) :
    (swap M N).hom.val.app (Opposite.op U) (pureTensor u v) = pureTensor v u := by
  have he := (Twist.adj S).unit.naturality
    (β_ ((underlying S).obj M) ((underlying S).obj N)).hom
  exact congrArg (fun f ↦ f.app (Opposite.op U)
    (TensorProduct.tmul (R S U) u v)) he.symm

end HolBundle


end ANNS.ChapterIII.ComplexGeometry

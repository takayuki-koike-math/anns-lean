module

public import ANNSUedaBridge.FormalOverGlue

/-! # ANNS IV.6.15, arbitrary dimension. The morphism on the restricted ringed space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed Modules Descent Descent.Frame
namespace FormalPrinciple.OverMap
universe u
variable {B : RingedSpace.{u}} {M N : Modules.Mod B}
  {ι : Type u} {P : ι → Opens B} {D T S : Opens B}

variable (f : LocalMap M N P)

def lin (h : T ≤ iSup P) : sec M T →ₗ[R B T] sec N T where
  toFun := app f h
  map_add' a b := by
    apply section_ext h
    intro i
    rw [res_add, formula f h _ i _ inf_le_right, formula f h _ i _ inf_le_right,
      formula f h _ i _ inf_le_right,res_add,map_add]
  map_smul' r a := by
    apply section_ext h
    intro i
    change _ = resM _ (r • _)
    rw [res_smul, formula f h _ i _ inf_le_right,formula f h _ i _ inf_le_right,
      res_smul,map_smul]

theorem natural (h : T ≤ iSup P) (k : D ≤ T) (a : sec M T) :
    app f (k.trans h) (resM k a) = resM k (app f h a) := by
  apply section_ext (k.trans h)
  intro i
  rw [res_comp,formula f (k.trans h) _ i _ inf_le_right,formula f h _ i _ inf_le_right,res_comp]

def hom (h : S ≤ iSup P) : M.over S ⟶ N.over S where
  val := {
    app Y := ModuleCat.ofHom (lin f (Y.unop.hom.le.trans h))
    naturality := by
      intro A Z g
      ext a
      exact natural f (A.unop.hom.le.trans h) g.unop.left.le a }

end FormalPrinciple.OverMap
end
end ANNS.ChapterIV.JetTopology

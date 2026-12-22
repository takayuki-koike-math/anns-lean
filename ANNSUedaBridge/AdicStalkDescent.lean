module

public import ANNSUedaBridge.AdicSheaf

/-! # ANNS IV.2.20–24. Maps from a stalk obtained by evaluating compatible ring homomorphisms -/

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

open CategoryTheory Opposite CategoryTheory.Limits
open scoped Classical
namespace FormalPrinciple.Change

variable {X : TopCat.{0}} {x : X} {F : X.Presheaf CommRingCat.{0}}
    {B : Type} [CommRing B]

structure Evaluation (F : X.Presheaf CommRingCat.{0}) (x : X) (B : Type) [CommRing B] where
  read : ∀ (U : Opens X), x ∈ U → (F.obj (op U)) →+* B
  comp : ∀ {U V : Opens X} (i : V ⟶ U) (h : x ∈ V) (s : F.obj (op U)),
    read V h (F.map i.op s) = read U (i.le h) s

namespace Evaluation
variable (e : Evaluation F x B)
def cone : Cocone ((OpenNhds.inclusion x).op ⋙ F) where
  pt := CommRingCat.of B
  ι :=
    { app := fun V => CommRingCat.ofHom (e.read V.unop.val V.unop.property)
      naturality := by
        intro U V i
        ext a
        exact e.comp ((OpenNhds.inclusion x).map i.unop) V.unop.property a }

def hom : F.stalk x →+* B := (colimit.desc _ e.cone).hom

theorem formula {U : Opens X} (h : x ∈ U) (s : F.obj (op U)) :
    e.hom (F.germ U x h s) = e.read U h s :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (colimit.ι_desc e.cone (op ⟨U,h⟩))) s

end Evaluation
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology

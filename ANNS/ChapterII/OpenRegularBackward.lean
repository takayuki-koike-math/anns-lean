module

public import ANNS.ChapterII.OpenRegularForward

/-! # ANNS II.3.64–67. Subspace and ambient representatives give isomorphic ring sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter Topology

namespace ANNS.ChapterII.FunctionRegularity.OpenRestriction

universe u
open SheafModules
open SheafModules.CompactMV.Intrinsic (ambient onRing onOpen inc)

variable {X : TopCat.{u}} (W : Opens X) (P : FunctionRegularity X)
    (Q : FunctionRegularity (TopCat.of W))

def backward (h : Compatible W P Q) (A : Opens W) :
    Q.ring A →+* P.ring ((ambient W).obj A) where
  toFun s := ⟨s.val ∘ project W A,by
    intro x
    obtain ⟨B,hx,i,f,hf⟩ :=
      (show Q.represents.sheafify.pred s.val from s.property) (project W A x)
    let g := Function.extend (Subtype.val : W → X) f (0 : X → ℂ)
    have eg : (fun y : W ↦ g y.val) = f :=
      funext fun y ↦ Subtype.val_injective.extend_apply _ _ y
    refine ⟨(ambient W).obj B,⟨(project W A x).val,hx,rfl⟩,(ambient W).map i,g,?_⟩
    rintro ⟨_,y,hy,rfl⟩
    refine ⟨(h g y).mp ?_,?_⟩
    · rw [eg]
      exact (hf ⟨y,hy⟩).1
    · exact (congrFun eg y).trans (hf ⟨y,hy⟩).2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def fromLocal (h : Compatible W P Q) : Q.sheaf ⟶ onRing P.sheaf W where
  hom := { app := fun A ↦ RingCat.ofHom (backward W P Q h A.unop)
           naturality := fun _ _ _ ↦ rfl }

def iso (h : Compatible W P Q) : onRing P.sheaf W ≅ Q.sheaf where
  hom := toLocal W P Q h
  inv := fromLocal W P Q h
  hom_inv_id := rfl
  inv_hom_id := rfl

end ANNS.ChapterII.FunctionRegularity.OpenRestriction

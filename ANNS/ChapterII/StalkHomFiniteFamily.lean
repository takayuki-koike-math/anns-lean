module

public import ANNS.ChapterII.StalkHomRepresentatives

/-! # ANNS II.3.103–104. Realizing finitely many germs and testing finitely many equalities on a common neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}
 {x : X}
open Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf dual scalars sections atOpen eval)
attribute [local instance] InternalHom.sectionModule

variable {I : Type u} [Finite I]

theorem common_reps (hu : x ∈ U) (w : I → stalk M x) :
    ∃ T ≤ U, ∃ (ht : x ∈ T) (a : I → sec M T), ∀ j, germ M ht (a j) = w j := by
  choose W k h s hs using fun i ↦ rep hu (w i)
  have ht : x ∈ U ⊓ iInf W := ⟨hu,common W h⟩
  let l (j : I) : U ⊓ iInf W ≤ W j := inf_le_right.trans (iInf_le W j)
  exact ⟨_,inf_le_left,ht,fun j ↦ resM (l j) (s j),fun j ↦
    (germ_res (l j) (s j) ht).trans (hs j)⟩

theorem common_eq (hu : x ∈ U) (a b : I → sec M U)
    (he : ∀ i, germ M hu (a i) = germ M hu (b i)) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ ∀ i, resM k (a i) = resM k (b i) := by
  choose W hw m l h using fun j ↦ equal_after hu hu (a j) (b j) (he j)
  have hd : x ∈ U ⊓ iInf W := ⟨hu,common W hw⟩
  refine ⟨_,inf_le_left,hd,?_⟩
  intro j
  let k : U ⊓ iInf W ≤ W j := inf_le_right.trans (iInf_le W j)
  have hc := congrArg (resM k) (h j)
  rw [res_comp,res_comp] at hc
  exact hc

end ANNS.ChapterII.Ringed.StalkHom

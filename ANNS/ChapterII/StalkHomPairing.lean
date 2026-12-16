module

public import ANNS.ChapterII.StalkHomDual
public import ANNS.ChapterII.RankDescentHomRank

/-! # ANNS II.3.103–104. Identify evaluation, rank-one operators and biduality on stalks. -/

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

open scoped TensorProduct
open InternalHom (evaluation pairing dual_finite bidual)
open RankDescent (pureTensor pairing_pure)

theorem evaluation_section (a : sec M U) (φ : sec (dual M) U) :
    (evaluation M).val.app (op U) (pureTensor a φ) = eval φ le_rfl a :=
  congrArg (fun g ↦ g.app (op U) (a ⊗ₜ[R X U] φ)) (InternalHom.evaluation_unit M)

theorem evaluation_stalk (h : FiniteLocallyFree M) (v : stalk M x) (φ : stalk (dual M) x) :
    ringEquiv x (pointMap x (evaluation M)
      ((tensorEquiv M (dual M) x).symm (v ⊗ₜ[X.presheaf.stalk x] φ))) =
      dualEquiv h x φ v := by
  obtain ⟨U,hu,a,b,rfl,rfl⟩ := two v φ
  rw [tensorEquiv_symm_pure,pointMap_germ,evaluation_section,dualEquiv_germ]
  exact ringEquiv_germ hu _

theorem pairing_stalk (h : FiniteLocallyFree M)
    (w : stalk N x) (φ : stalk (dual M) x) (v : stalk M x) :
    homEquiv h N x (pointMap x ((pairing M).app N)
      ((tensorEquiv N (dual M) x).symm (w ⊗ₜ[X.presheaf.stalk x] φ))) v =
      dualEquiv h x φ v • w := by
  obtain ⟨U,hu,b,c,a,rfl,rfl,rfl⟩ := three w φ v
  erw [tensorEquiv_symm_pure,pointMap_germ,pairing_pure,homEquiv_germ,
    InternalHom.rankOne_apply,Framing.resM_id,germ_smul,dualEquiv_germ]

theorem bidual_stalk (h : FiniteLocallyFree M) (v : stalk M x) (φ : stalk (dual M) x) :
    dualEquiv (dual_finite h) x (pointMap x (bidual M) v) φ = dualEquiv h x φ v := by
  obtain ⟨U,hu,a,b,rfl,rfl⟩ := two v φ
  rw [pointMap_germ,dualEquiv_germ,InternalHom.bidual_apply,Framing.resM_id,dualEquiv_germ]

end ANNS.ChapterII.Ringed.StalkHom

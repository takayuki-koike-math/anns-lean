module

public import ANNS.ChapterII.BundleBaseChangeSections

/-! # ANNS II.3.99, II.3.103, II.3.108. The comparison morphism from the adjunction of pullback and pushforward. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleBaseChange

open Modules Descent Descent.Frame Twist.LocalCoordinates BundleSections
open InternalHom (space)
open PullbackStalk (preimage pullSection)
open scoped Classical
attribute [local instance] PointFiber.fiberModule
variable {S T : TopCat.{0}} {A : Functions S} {B : Functions T}
    (g : A.object ⟶ B.object) {U D : Opens T}
    {V : T → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular A W}

variable {g} {b : FamilyOver g V W}

namespace Admissible
variable (h : Admissible g P Q b)

def arrow {R : RingCat.{0}} (X Y : ModuleCat.{0} R) (l : X →ₗ[R] Y) : X ⟶ Y :=
  ModuleCat.ofHom l

def toDirect : P.sheaf ⟶ (direct (ringHom g)).obj Q.sheaf where
  val := {
    app U := arrow (sec P.sheaf U.unop) (sec ((direct (ringHom g)).obj Q.sheaf) U.unop)
      (h.linear U.unop)
    naturality := by
      intro D E i
      ext a
      apply Q.ext
      intro x
      rfl }

def hom : (inverse (ringHom g)).obj P.sheaf ⟶ Q.sheaf :=
  (Modules.homEquiv (ringHom g) P.sheaf Q.sheaf).symm h.toDirect

theorem adjoint :
    (proposition_3_99_ii (ringHom g)).unit.app P.sheaf ≫
      (direct (ringHom g)).map h.hom = h.toDirect := by
  have he := (Modules.homEquiv (ringHom g) P.sheaf Q.sheaf).apply_symm_apply h.toDirect
  rw [Modules.homEquiv,Adjunction.homEquiv_unit] at he
  exact he

theorem hom_pullSection (s : sec P.sheaf U) :
    h.hom.val.app (op (preimage (ringHom g) U)) (pullSection (ringHom g) P.sheaf U s) =
      h.lift s :=
  congrArg (fun m : P.sheaf ⟶ (direct (ringHom g)).obj Q.sheaf ↦ m.val.app (op U) s) h.adjoint

theorem hom_eval (s : sec P.sheaf U) (x : preimage (ringHom g) U) :
    Q.ev (h.hom.val.app (op (preimage (ringHom g) U)) (pullSection (ringHom g) P.sheaf U s)) x =
      b x.val (P.ev s ⟨base g x.val,x.property⟩) :=
  congrArg (fun z ↦ Q.ev z x) (h.hom_pullSection s)

end Admissible

end ANNS.ChapterII.Ringed.BundleBaseChange

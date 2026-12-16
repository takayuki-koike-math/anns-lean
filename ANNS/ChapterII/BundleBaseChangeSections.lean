module

public import ANNS.ChapterII.PointFiberBundleMap
public import ANNS.ChapterII.PointFiberFormula
public import ANNS.ChapterII.PointFiberDimension

/-! # ANNS II.3.99, II.3.103, II.3.108. Maps of sheaves of sections over a given map of complex function spaces. -/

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

abbrev base : S ⟶ T := g.val.base

abbrev ringHom : space A ⟶ space B := g.val.toShHom

abbrev FamilyOver (V : T → Type) (W : S → Type) [∀ y, AddCommGroup (V y)]
    [∀ y, Module ℂ (V y)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] :=
  ∀ x : S, V (base g x) →ₗ[ℂ] W x

def Admissible (P : Regular B V) (Q : Regular A W) (b : FamilyOver g V W) : Prop :=
  ∀ (s : ∀ y, V y) (D : Opens T), (∀ y ∈ D, P.good s y) →
    ∀ x : S, base g x ∈ D → Q.good (fun z ↦ b z (s (base g z))) x

variable {g} {b : FamilyOver g V W}

namespace Admissible
variable (h : Admissible g P Q b)

def lift (s : sec P.sheaf U) : sec Q.sheaf (preimage (ringHom g) U) := by
  refine (show Q.sections (preimage (ringHom g) U) from
    ⟨fun x ↦ b x.val (P.ev s ⟨base g x.val,x.property⟩),?_⟩)
  intro x
  obtain ⟨D,hD,k,f,hf⟩ := (show P.sections U from s).property ⟨base g x.val,x.property⟩
  refine ⟨preimage (ringHom g) D,hD,(Opens.map (base g)).map k,fun z ↦ b z (f (base g z)),?_⟩
  intro z
  exact ⟨h f D (fun y hy ↦ (hf ⟨y,hy⟩).1) z.val z.property,
    congrArg (b z.val) (hf ⟨base g z.val,z.property⟩).2⟩

theorem lift_apply (s : sec P.sheaf U) (x : preimage (ringHom g) U) :
    Q.ev (h.lift s) x = b x.val (P.ev s ⟨base g x.val,x.property⟩) := rfl

def linear (U : Opens T) :
    sec P.sheaf U →ₗ[R (space B) U] sec ((direct (ringHom g)).obj Q.sheaf) U where
  toFun := h.lift
  map_add' s t := by
    apply Q.ext
    intro x
    exact map_add (b x.val) (P.ev s ⟨base g x.val,x.property⟩) (P.ev t ⟨base g x.val,x.property⟩)
  map_smul' r s := by
    apply Q.ext
    intro x
    let y : U := ⟨base g x.val,x.property⟩
    refine (map_smul (b x.val) (BundleSections.value B y r) (P.ev s y)).trans ?_
    exact congrArg (fun c : ℂ ↦ c • b x.val (P.ev s y)) (Functions.sharp_value g U r x).symm

end Admissible

end ANNS.ChapterII.Ringed.BundleBaseChange

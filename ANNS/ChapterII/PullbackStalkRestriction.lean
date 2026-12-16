module

public import ANNS.ChapterII.PullbackStalkConverse

/-! # ANNS II.3.99 and II.3.107. The coefficient module after restriction of scalars, computed at a point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

def baseSharp : X ⟶ sourceRinged f :=
  definition_3_92 (𝟙 X.carrier) ⟨(adjointSharp f).hom⟩

abbrev coefficient : (sourceRinged f).presheaf.stalk x →+* X.presheaf.stalk x := sharp (baseSharp f) x

def rule : AdditiveRule (asModule f).val x (X.presheaf.stalk x) where
  val {_} hu := (germR (X := X) hu).toAddMonoidHom
  res {_ _} h ht a := germR_res (X := X) h a ht

def readScalar : stalk (asModule f) x →+ X.presheaf.stalk x := (rule f x).lift

theorem readScalar_germ (hv : x ∈ V) (r : R X V) :
    readScalar f x (germ (asModule f) hv r) = germR hv r :=
  (rule f x).value_germ hv r

theorem readScalar_bijective : Function.Bijective (readScalar f x) := by
  constructor
  · intro a b h
    obtain ⟨U,hu,s,t,rfl,rfl⟩ := two a b
    rw [readScalar_germ,readScalar_germ] at h
    obtain ⟨T,ht,i,j,e⟩ := X.presheaf.germ_eq x hu hu s t h
    refine (germ_res (M := asModule f) i.le s ht).symm.trans
      (Eq.trans ?_ (germ_res (M := asModule f) j.le t ht))
    exact congrArg (germ (asModule f) ht) e
  · intro a
    obtain ⟨U,hu,s,rfl⟩ := X.presheaf.exists_germ_eq a
    exact ⟨germ (asModule f) hu s,readScalar_germ f x hu s⟩

theorem coefficient_germ (hv : x ∈ V) (r : R (sourceRinged f) V) :
    coefficient f x (germR (X := sourceRinged f) hv r) =
      germR hv (((adjointSharp f).hom.app (op V)).hom r) :=
  sharp_germ (baseSharp f) x hv r

theorem readScalar_smul (r : (sourceRinged f).presheaf.stalk x) (a : stalk (asModule f) x) :
    readScalar f x (r • a) = coefficient f x r * readScalar f x a := by
  obtain ⟨T,ht,k,s,_,rfl,rfl,_⟩ := scalar r a a
  rw [← germ_smul,readScalar_germ,coefficient_germ,readScalar_germ]
  exact (germR (X := X) ht).map_mul _ _

def moduleEquiv :
    letI := (coefficient f x).toAlgebra
    stalk (asModule f) x ≃ₗ[(sourceRinged f).presheaf.stalk x] X.presheaf.stalk x := by
  let := (coefficient f x).toAlgebra
  exact LinearEquiv.ofBijective
    (show stalk (asModule f) x →ₗ[(sourceRinged f).presheaf.stalk x] X.presheaf.stalk x from
      { readScalar f x with map_smul' := readScalar_smul f x }) (readScalar_bijective f x)

end ANNS.ChapterII.Ringed.PullbackStalk

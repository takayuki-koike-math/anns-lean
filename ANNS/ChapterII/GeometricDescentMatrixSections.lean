module

public import ANNS.ChapterII.GeometricDescentCore

/-! # ANNS II.3.103. Recover a ComplexGLᵣ-valued section from regular entries of the matrix and its inverse. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

abbrev ComplexGL (r : ℕ) := CousinData.Vector.GLr r

theorem matrix_ext {g h : Rect (X := space B) r r U}
    (he : ∀ x : U, (atPoint B x).mapMatrix g = (atPoint B x).mapMatrix h) : g = h := by
  ext i j
  apply Subtype.ext
  funext x
  exact congrArg (fun m : Matrix (Fin r) (Fin r) ℂ ↦ m i j) (he x)

theorem evaluate_ext {g h : GLr (X := space B) r U}
    (he : ∀ x : U, evaluate B x g = evaluate B x h) : g = h :=
  Units.ext (matrix_ext (B := B) (U := U)
    (fun x ↦ congrArg (fun m : ComplexGL r ↦ m.val) (he x)))

def entries (B : Functions S) (U : Opens S) (a : S → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ i j x, x ∈ U → B.good (fun y ↦ a y i j) x

def fromEntries (B : Functions S) (U : Opens S) (a : S → Matrix (Fin r) (Fin r) ℂ)
    (h : entries B U a) : Rect (X := space B) r r U :=
  Matrix.of (fun i j ↦ show B.ring U from
    ⟨fun x ↦ a x.val i j, TopCat.PrelocalPredicate.sheafifyOf (P := B.represents)
      ⟨fun y ↦ a y i j,fun x ↦ ⟨h i j x.val x.property,rfl⟩⟩⟩)

theorem fromEntries_value (a : S → Matrix (Fin r) (Fin r) ℂ) (h : entries B U a) (x : U) :
    (atPoint B x).mapMatrix (fromEntries B U a h) = a x.val := by
  ext i j
  rfl

def RegularGL (B : Functions S) (U : Opens S) (f : S → ComplexGL r) : Prop :=
  entries B U (fun x ↦ (f x).val) ∧ entries B U (fun x ↦ (f x).inv)

def sectionGL (B : Functions S) (U : Opens S) (f : S → ComplexGL r) (hf : RegularGL B U f) :
    GLr (X := space B) r U where
  val := fromEntries B U _ hf.1
  inv := fromEntries B U _ hf.2
  val_inv := by
    apply matrix_ext
    intro x
    rw [map_mul,fromEntries_value,fromEntries_value,map_one]
    exact (f _).val_inv
  inv_val := by
    apply matrix_ext
    intro x
    rw [map_mul,fromEntries_value,fromEntries_value,map_one]
    exact (f _).inv_val

theorem sectionGL_value (f : S → ComplexGL r) (hf : RegularGL B U f) (x : U) :
    evaluate B x (sectionGL B U f hf) = f x.val :=
  Units.ext (fromEntries_value _ hf.1 x)

end ANNS.ChapterII.Ringed.GeometricDescent

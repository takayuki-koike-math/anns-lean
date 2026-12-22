module

public import ANNS.ChapterIII.FlatTransitions
public import ANNS.ChapterIII.BundleFromCocycle

/-! # ANNS V.4.7. A rank-one cocycle from the given scalar transition functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2530000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle ComplexTangent
open Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] (A : Atlas X)
variable {n : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {ρ τ : J → J → X → ℂ}
open AlgebraicGeometry ANNS.ChapterII.Ringed RankDescent Descent Descent.Frame
open InternalHom (space)
open scoped Matrix Bundle
namespace Flat
variable (h : Flat U ρ)

def matrix (i j : J) : GLr (X := space A.functions) 1 (U i ⊓ U j) := by
  let w := U i ⊓ U j
  let a := A.ofGood w (ρ i j) fun _ hz => h.good A i j hz.1 hz.2
  let b := A.ofGood w (ρ j i) fun _ hz => h.good A j i hz.2 hz.1
  have hab : a * b = 1 := by
    apply Subtype.ext
    funext x
    exact h.cancel i j x.property.1 x.property.2
  refine ⟨fun _ _ => a,fun _ _ => b,?_,?_⟩
  · apply Matrix.ext
    intro l k
    rw [Subsingleton.elim l 0,Subsingleton.elim k 0,Matrix.mul_apply,Fin.sum_univ_one,
      Matrix.one_apply_eq]
    exact hab
  · apply Matrix.ext
    intro l k
    rw [Subsingleton.elim l 0,Subsingleton.elim k 0,Matrix.mul_apply,Fin.sum_univ_one,
      Matrix.one_apply_eq]
    exact (mul_comm _ _).trans hab

def descent (cover : iSup U = ⊤) : RankDescent.Cocycle (space A.functions) 1 where
  I := J
  U := U
  cover := cover
  matrix := h.matrix A
  cocycle i j k := by
    apply Units.ext
    apply Matrix.ext
    intro l m
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_one,resGL_apply,resGL_apply,resGL_apply]
    apply Subtype.ext
    funext x
    exact h.chain i j k x.val x.property.1.1 x.property.1.2 x.property.2

end Flat

end ANNS.ChapterIII.FlatPrimitive

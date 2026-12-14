module

public import ANNS.ChapterI.SimplicialCochainIso
public import Mathlib.LinearAlgebra.Pi

/-! # Coefficient maps on actual simplicial cochains

The map is pointwise application of the prescribed coefficient map. Its
compatibility with the alternating-face differential and pullback is
proved, so coefficient identifications do not replace the comparison map
by an arbitrary isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.SimplicialCochains

universe u v w
variable (X : SSet.{u}) {F : Type v} {G : Type w}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

def coefficientMap (f : F →ₗ[ℂ] G) (n : ℕ) : Cochain X F n →ₗ[ℂ] Cochain X G n where
  toFun c s := f (c s)
  map_add' c d := by funext s; exact map_add f _ _
  map_smul' z c := by funext s; exact map_smul f z _

theorem coefficientMap_apply (f : F →ₗ[ℂ] G) (n : ℕ) (c : Cochain X F n)
    (s : X _⦋n⦌) : coefficientMap X f n c s=f (c s) := rfl

theorem coefficientMap_differential (f : F →ₗ[ℂ] G) (n : ℕ) (c : Cochain X F n) :
    coefficientMap X f (n+1) (differential X F n c)=
      differential X G n (coefficientMap X f n c) := by
  funext s
  simp only [coefficientMap_apply,differential_apply,map_sum,map_zsmul]

def coefficientCohomologyMap (f : F →ₗ[ℂ] G) (n : ℕ) : Cohomology X F n →ₗ[ℂ] Cohomology X G n :=
  NonnegativeCohomology.cohomologyMap (differential X F) (differential_square X F)
    (differential X G) (differential_square X G) (coefficientMap X f)
    (coefficientMap_differential X f) n

def coefficientEquiv (e : F ≃ₗ[ℂ] G) (n : ℕ) : Cochain X F n ≃ₗ[ℂ] Cochain X G n :=
  LinearEquiv.piCongrRight (fun _ ↦ e)

theorem coefficientEquiv_apply (e : F ≃ₗ[ℂ] G) (n : ℕ) (c : Cochain X F n)
    (s : X _⦋n⦌) : coefficientEquiv X e n c s=e (c s) := rfl

def coefficientCohomologyEquiv (e : F ≃ₗ[ℂ] G) (n : ℕ) : Cohomology X F n ≃ₗ[ℂ] Cohomology X G n :=
  NonnegativeCohomology.cohomologyEquiv (differential X F) (differential_square X F)
    (differential X G) (differential_square X G) (coefficientEquiv X e)
    (coefficientMap_differential X e.toLinearMap) n

theorem coefficientCohomologyEquiv_toLinearMap (e : F ≃ₗ[ℂ] G) (n : ℕ) :
    (coefficientCohomologyEquiv X e n).toLinearMap=coefficientCohomologyMap X e.toLinearMap n := rfl

theorem coefficientMap_pullback {Y : SSet.{u}} (f : F →ₗ[ℂ] G) (g : X ⟶ Y)
    (n : ℕ) (c : Cochain Y F n) :
    coefficientMap X f n (pullback F g n c)=pullback G g n (coefficientMap Y f n c) := rfl

def rankOneCohomologyEquiv (n : ℕ) : Cohomology X (Fin 1 → ℂ) n ≃ₗ[ℂ] Cohomology X ℂ n :=
  coefficientCohomologyEquiv X (LinearEquiv.funUnique (Fin 1) ℂ ℂ) n

end ANNS.SimplicialCochains

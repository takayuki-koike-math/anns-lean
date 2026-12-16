module

public import ANNS.ChapterII.GeometricDescentOperatorFrame

/-! # ANNS II.3.103. A linear frame on a Hom space with the specified ordering of entries. -/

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

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (c : F ≃L[ℂ] (Fin r → ℂ)) (d : G ≃L[ℂ] (Fin s → ℂ))

def operatorRead : (F →L[ℂ] G) →ₗ[ℂ] (Fin (r*s) → ℂ) where
  toFun a k := d (a (c.symm (Pi.single (finProdFinEquiv.symm k).1 1))) (finProdFinEquiv.symm k).2
  map_add' a b := by funext i; simp
  map_smul' a b := by funext i; simp

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ F] in
theorem operatorRead_apply (a : F →L[ℂ] G) (v : F) :
    asMatrix (operatorRead c d a) *ᵥ c v = d (a v) := by
  funext j
  let l := (ContinuousLinearMap.proj j).comp (d.toContinuousLinearMap.comp a)
  refine Eq.trans ?_ (dualRead_apply c l v)
  rw [mulVec,dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change d (a (c.symm (Pi.single (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 1)))
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 * c v i = _
  rw [Equiv.symm_apply_apply]
  rfl

def operatorCoordinates : (F →L[ℂ] G) ≃L[ℂ] (Fin (r*s) → ℂ) :=
  (LinearEquiv.ofBijective (operatorRead c d) (by
    constructor
    · intro a b h
      apply ContinuousLinearMap.ext
      intro v
      apply d.injective
      rw [← operatorRead_apply c d a v,← operatorRead_apply c d b v,h]
    · intro x
      let l := (asMatrix x).mulVecLin
      let a := (d.symm.toLinearEquiv.toLinearMap.comp
        (l.comp c.toLinearEquiv.toLinearMap)).toContinuousLinearMap
      refine ⟨a,?_⟩
      funext k
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      change d (a (c.symm (Pi.single (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 1)))
        (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
      rw [Equiv.symm_apply_apply]
      change d (d.symm (asMatrix x *ᵥ c (c.symm (Pi.single i 1)))) j = _
      rw [d.apply_symm_apply,c.apply_symm_apply,mulVec_single_one]
      rfl)).toContinuousLinearEquiv

theorem operatorCoordinates_apply (a : F →L[ℂ] G) (v : F) :
    asMatrix (operatorCoordinates c d a) *ᵥ c v = d (a v) :=
  operatorRead_apply c d a v

end ANNS.ChapterII.Ringed.GeometricDescent

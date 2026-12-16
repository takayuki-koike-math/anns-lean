module

public import ANNS.ChapterII.GeometricDescentDuality
public import ANNS.ChapterII.BundleSheafAtlas
public import Mathlib.Topology.VectorBundle.Hom

/-! # ANNS II.3.103. Dual coordinates for the mathlib bundle of complex continuous linear functionals. -/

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

open scoped Bundle
open FiberBundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]

variable (c : F ≃L[ℂ] (Fin r → ℂ))

def dualRead : (F →L[ℂ] ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun a i := a (c.symm (Pi.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℂ F] in
theorem dualRead_apply (a : F →L[ℂ] ℂ) (v : F) :
    dualRead c a ⬝ᵥ c v = a v := by
  have he : ∑ i, c v i • c.symm (Pi.single i 1) = v := by
    apply c.injective
    rw [map_sum]
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  refine Eq.trans ?_ (congrArg a he)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def dualCoordinates : (F →L[ℂ] ℂ) ≃L[ℂ] (Fin r → ℂ) :=
  (LinearEquiv.ofBijective (dualRead c) (by
    constructor
    · intro a b h
      exact ContinuousLinearMap.ext (fun v ↦ by
        rw [← dualRead_apply c a v,← dualRead_apply c b v,h])
    · intro x
      refine ⟨∑ i, x i • (ContinuousLinearMap.proj i).comp c.toContinuousLinearMap,?_⟩
      funext j
      change (∑ i, x i • (ContinuousLinearMap.proj i).comp c.toContinuousLinearMap)
        (c.symm (Pi.single j 1)) = x j
      simp [Pi.single_apply])).toContinuousLinearEquiv

theorem dualCoordinates_pair (a : F →L[ℂ] ℂ) (v : F) :
    dualCoordinates c a ⬝ᵥ c v = a v := dualRead_apply c _ _

abbrev DualFiber (V : S → Type) [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] (x : S) :=
  V x →L[ℂ] Bundle.Trivial S ℂ x

def evaluation (x : S) (a : DualFiber V x) (v : V x) : ℂ := a v

abbrev dualAtlas (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : S → Type) [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] (i : S) :=
  trivializationAt (F →L[ℂ] ℂ) (DualFiber V) i

omit [FiniteDimensional ℂ F] in
theorem dual_coord (i x : S) (hx : x ∈ (trivializationAt F V i).baseSet)
    (a : DualFiber V x) (v : V x) :
    (dualAtlas F V i).continuousLinearMapAt ℂ x a
      ((trivializationAt F V i).continuousLinearMapAt ℂ x v) = a v := by
  have hz : x ∈ (dualAtlas F V i).baseSet := ⟨hx,Set.mem_univ _⟩
  rw [(dualAtlas F V i).continuousLinearMapAt_apply_of_mem ℂ hz]
  change (trivializationAt ℂ (Bundle.Trivial S ℂ) i).continuousLinearMapAt ℂ x
    (a ((trivializationAt F V i).symmL ℂ x ((trivializationAt F V i).continuousLinearMapAt ℂ x v))) = _
  rw [(trivializationAt F V i).symmL_continuousLinearMapAt hx,
    (trivializationAt ℂ (Bundle.Trivial S ℂ) i).continuousLinearMapAt_apply_of_mem ℂ
      (show x ∈ _ from Set.mem_univ x)]
  rfl

end ANNS.ChapterII.Ringed.GeometricDescent

module

public import ANNS.ChapterI.SphereIntegralFormula

/-! # ANNS I.7.18 — invariance of dimension via punctured-space homology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.Spheres

open ANNS.AlgebraicTopology CategoryTheory.Limits Metric


def sphereComparison {n m : ℕ} (e : Eucl (n+1) ≃ₜ Eucl (m+1)) (q : ℕ) :
    H n q ≅ H m q :=
  (puncturedHomologyIso (Eucl (n+1)) q).symm ≪≫
    singularHomologyIsoOfHomotopyEquiv (puncturedHomeomorph e).toHomotopyEquiv Z q ≪≫
    puncturedHomologyIso (Eucl (m+1)) q

theorem dimension_le {n m : ℕ} (e : Eucl (n+1) ≃ₜ Eucl (m+1)) : n ≤ m := by
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hz := (off_degree m (k+1) (by omega) (by omega)).of_iso (sphereComparison e (k+1))
  have hs : Subsingleton (ULift.{0} ℤ) := ModuleCat.isZero_iff_subsingleton.mp
    (hz.of_iso (topDegree k).symm)
  exact one_ne_zero (hs.elim (1 : ULift.{0} ℤ) 0)

/-- The Euclidean theorem, including the zero-dimensional case. -/
theorem euclidean_dimension {n m : ℕ} (e : Eucl n ≃ₜ Eucl m) : n = m := by
  match n,m with
  | 0,0 => rfl
  | 0,m+1 =>
    have : Subsingleton (Eucl (m+1)) := e.surjective.subsingleton
    exact False.elim (not_subsingleton (Eucl (m+1)) this)
  | n+1,0 =>
    have : Subsingleton (Eucl (n+1)) := e.symm.surjective.subsingleton
    exact False.elim (not_subsingleton (Eucl (n+1)) this)
  | n+1,m+1 => exact congrArg Nat.succ (le_antisymm (dimension_le e) (dimension_le e.symm))

theorem mini_exercise_7_18 {n m : ℕ} (e : (Fin n → ℝ) ≃ₜ (Fin m → ℝ)) : n = m :=
  euclidean_dimension (((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.trans e).trans
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.symm)

/-- Arbitrary finite-dimensional real Hausdorff topological vector spaces. -/
theorem finrank_eq_of_homeomorph {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₜ F) : Module.finrank ℝ E = Module.finrank ℝ F := by
  let a : Eucl (Module.finrank ℝ E) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    finrank_euclideanSpace_fin
  let b : Eucl (Module.finrank ℝ F) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq
    finrank_euclideanSpace_fin
  exact euclidean_dimension ((a.toHomeomorph.trans e).trans b.toHomeomorph.symm)

end ANNS.Spheres

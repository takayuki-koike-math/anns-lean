module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-! # ANNS I.6: finite-dimensional topological vector spaces -/

@[expose] public section

namespace ANNS.ChapterI

variable {V W : Type*}
variable [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
variable [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
variable [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
variable [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]

/-- ANNS Theorem I.6.4(i): the coordinate map of any basis is a linear homeomorphism.
The inverse of `b.equivFun` is precisely the finite linear combination of basis vectors. -/
noncomputable def theorem_6_4_i [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V) : (ι → ℂ) ≃L[ℂ] V where
  toLinearEquiv := b.equivFun.symm
  continuous_toFun := b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional

/-- ANNS Theorem I.6.4(ii), for arbitrary topological vector-space targets. -/
theorem theorem_6_4_ii [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W) : Continuous f :=
  f.continuous_of_finiteDimensional

/-- ANNS Theorem I.6.4(iii); weak local compactness already suffices. -/
theorem theorem_6_4_iii [WeaklyLocallyCompactSpace V] : FiniteDimensional ℂ V :=
  FiniteDimensional.of_locallyCompactSpace ℂ

open scoped ComplexOrder

omit [T2Space V] in
/-- ANNS I.6.26: a continuous complex-linear functional on a vector subspace
extends to the whole locally convex space. The topology on `S` is the subspace topology. -/
theorem theorem_6_26 [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℂ V] (S : Submodule ℂ V) :
    Function.Surjective (fun g : V →L[ℂ] ℂ => g.comp S.subtypeL) := by
  intro f
  obtain ⟨g, hg⟩ := StrongDual.exists_extension S f
  exact ⟨g, ContinuousLinearMap.ext hg⟩

end ANNS.ChapterI

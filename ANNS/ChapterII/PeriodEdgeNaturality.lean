module

public import ANNS.ChapterII.PeriodEdgeIndependent
public import ANNS.ChapterI.SmoothSingularPeriodNaturality

/-! # ANNS II.3.81–84. Naturality of the actual period, de Rham and global Čech maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open LocalDeRham
variable {N : TopCat.{0}} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [ChartedSpace B N] [IsManifold 𝓘(ℝ,B) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (D' : SmoothBundle.AdaptedCenters (E := B) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (f : N ⟶ M) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [T2Space M] [T2Space N]
    [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem smooth_pull (m : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ m) :
    ordinarySmoothEquiv B N m (SingularEdge.ordinaryPull f ℂ m z) =
      SimplicialCochains.cohomologyPullback ℂ (simplicialMap f hf) m (ordinarySmoothEquiv E M m z) := by
  obtain ⟨a,rfl⟩ := exists_ordinary (M := M) m z
  have he : SingularEdge.ordinaryPull f ℂ m (singularClass m a) =
      singularClass m (pull (TopCat.toSSet.map f) m a) :=
    SingularEdge.ordinaryPull_class f (G := ℂ) (m := m) a
  rw [he,ordinary_value,ordinary_value]
  rfl

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem period_natural (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    ordinaryPeriodCohomology D' m (ManifoldDeRham.pullback D D' f hf m x) =
      SingularEdge.ordinaryPull f ℂ m (ordinaryPeriodCohomology D m x) := by
  apply (ordinarySmoothEquiv B N m).injective
  rw [ordinaryPeriod_restriction,periodCohomology_pullback,smooth_pull E f hf,
    ordinaryPeriod_restriction]

theorem example_3_82_natural (m : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ m) :
    example_3_82_cech D' m (SingularEdge.ordinaryPull f ℂ m z) =
      SingularEdge.globalPull f ℂ m (example_3_82_cech D m z) := by
  apply (example_3_82_cech D' m).symm.injective
  rw [AddEquiv.symm_apply_apply,example_3_82_all B D',SingularEdge.natural,
    ← example_3_82_all E D,AddEquiv.symm_apply_apply]

theorem deRham_natural (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    fromForms B D' m (ManifoldDeRham.pullback D D' f hf m x) =
      SingularEdge.globalPull f ℂ m (fromForms E D m x) := by
  apply (example_3_82_cech D' m).symm.injective
  rw [example_3_82_all B D', example_3_82_all B D', fromForms_period, SingularEdge.natural,fromForms_period,
    period_natural E D D' f hf]

end ANNS.ChapterII.CechPeriod

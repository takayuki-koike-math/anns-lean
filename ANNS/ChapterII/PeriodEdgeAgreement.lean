module

public import ANNS.ChapterII.PeriodEdgeComparison
public import ANNS.ChapterII.ConvexGoodComparison

/-! # ANNS II.3.81–84. The two comparison isomorphisms agree for every cover with contractible finite intersections. -/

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

open LocalDeRham LocalDeRham.ScalarDescent
variable (hu : iSup U = ⊤) (hU : Good U)

/-- On any good open cover the two comparison procedures agree in every degree. -/
theorem example_3_82_kappa (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    example_3_82_singular D m (proposition_3_81_good hu hU ℂ m z) =
      kappa (GX M ℂ) m hu z := by
  obtain ⟨x,rfl⟩ := (Primitive.globalComparison E U hU D hu m).surjective z
  rw [← singular_period U E D hu hU m x]
  exact (kappa_ordinary E U hU D hu m x).symm

theorem example_3_82_good (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    example_3_82_cech D m (proposition_3_81_good hu hU ℂ m z) =
      OrderedCech.leg (GX M ℂ).obj m hu z := by
  obtain ⟨x,rfl⟩ := (Primitive.globalComparison E U hU D hu m).surjective z
  rw [← singular_period U E D hu hU m x]
  exact (global_cech E U hU D hu m x).symm

theorem example_3_82_restrict (m : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ m) :
    example_3_82_cech D m z =
      OrderedCech.leg (GX M ℂ).obj m hu (singularToCech hu hU ℂ m z) := by
  rw [← example_3_82_good U E D hu hU, proposition_3_81_good, LinearEquiv.symm_apply_apply]

open SimplicialStars
variable (T : Triangulation M ι)

theorem example_3_82_triangulated (m : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ m) :
    example_3_82_cech D m z = (proposition_3_81 T ℂ m).symm z := by
  apply (proposition_3_81 T ℂ m).injective
  rw [example_3_82_restrict (stars T) E D (stars_cover T) (stars_good T),
    proposition_3_81_leg,AddEquiv.apply_symm_apply]
  exact (singularToCech (stars_cover T) (stars_good T) ℂ m).symm_apply_apply z

theorem example_3_82_triangulated_sheaf (m : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ m) :
    example_3_82_singular D m z = (proposition_3_81_sheaf T ℂ m).symm z := by
  rw [← example_3_82_compare,example_3_82_triangulated E D T]
  exact (proposition_3_81_cech T ℂ m).apply_symm_apply _

include D in
theorem independent {κ : Type} (S : Triangulation M κ) (m : ℕ) :
    proposition_3_81 T ℂ m = proposition_3_81 S ℂ m := by
  ext z
  apply (proposition_3_81 T ℂ m).symm.injective
  rw [AddEquiv.symm_apply_apply,← example_3_82_triangulated E D T,
    example_3_82_triangulated E D S, AddEquiv.symm_apply_apply]

end ANNS.ChapterII.CechPeriod

module

public import ANNS.ChapterII.PeriodEdgeKappa

/-! # ANNS II.3.81–84. The global maps of II.3.82 are independent even of the chosen smooth structure. -/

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
open OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (hu : iSup U = ⊤)

/-- The comparison via acyclic resolutions, actual integrals and ordinary singular
chains is exactly the comparison out of the Čech colimit of all covers. -/
theorem example_3_82_all (m : ℕ) (z : Global (GX M ℂ) m) :
    (example_3_82_cech D m).symm z = SingularEdge.comparison M ℂ m z := by
  obtain ⟨C,x,rfl⟩ := global_rep _ _ z
  rw [example_3_82_leg, SingularEdge.comparison_leg, ← example_3_82_cover C.family E D C.total,
    AddEquiv.symm_apply_apply]

theorem example_3_82_refinement (m : ℕ) (x : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    example_3_82_cech D m (SingularEdge.toSingular hu ℂ m x) =
      OrderedCech.leg (GX M ℂ).obj m hu x := by
  apply (example_3_82_cech D m).symm.injective
  rw [AddEquiv.symm_apply_apply,example_3_82_all E D,SingularEdge.comparison_leg]

def fromForms (m : ℕ) : ManifoldDeRham.Cohomology D m ≃+ Global (GX M ℂ) m :=
  (deRhamOrdinaryPeriodEquiv D m).toAddEquiv.trans (example_3_82_cech D m)

theorem fromForms_period (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    SingularEdge.comparison M ℂ m (fromForms E D m x) = ordinaryPeriodCohomology D m x := by
  rw [← example_3_82_all E D,fromForms,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

section Change
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
  (D' : SmoothBundle.AdaptedCenters (E := B) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

/-- The charted structures may even be different. -/
theorem cech_independent (m : ℕ) :
    example_3_82_cech D m = example_3_82_cech D' m := by
  apply AddEquiv.ext
  intro x
  apply (example_3_82_cech D m).symm.injective
  rw [AddEquiv.symm_apply_apply,example_3_82_all E D,← example_3_82_all B D',
    AddEquiv.symm_apply_apply]

theorem sheaf_independent (m : ℕ) :
    example_3_82_singular D m = example_3_82_singular D' m := by
  apply AddEquiv.ext
  intro x
  rw [← example_3_82_compare,← example_3_82_compare,cech_independent E D D']

end Change

end ANNS.ChapterII.CechPeriod

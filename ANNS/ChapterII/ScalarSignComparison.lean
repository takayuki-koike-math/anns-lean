module

public import ANNS.ChapterII.ScalarSignGlobal

/-! # ANNS II.3.82–84. Compatibility of the global Čech class and the explicit local primitives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.ScalarDescent

open OrderedCech.Comparison OrderedCech.TopologicalComparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type} (U : ι → Opens M) (hU : Good U)


open Bundle
variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hu : iSup U = ⊤)

theorem global_cech (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    OrderedCech.leg (GX M ℂ).obj m hu (Primitive.globalComparison E U hU D hu m x) =
      example_3_82_cech D m (SmoothSingular.ordinaryPeriodCohomology D m x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  apply (global_bijective (GX M ℂ) m).1
  rw [global_apply,example_3_82_compare, kappa_ordinary E U hU D hu]

theorem example_3_84_agrees (x : ManifoldDeRham.Cohomology D 1) :
    OrderedCech.leg (GX M ℂ).obj 1 hu (Primitive.example_3_84_global E U hU D hu x) =
      example_3_82_cech D 1 (SmoothSingular.ordinaryPeriodCohomology D 1 x) :=
  global_cech E U hU D hu 1 x

include D hU in
theorem kappa_bijective (m : ℕ) :
    Function.Bijective (kappa (GX M ℂ) m hu) := by
  let e := (Primitive.globalComparison E U hU D hu m).symm.trans
    ((deRham E D m).symm.toAddEquiv.trans (constantCohomology M m))
  have he : ⇑(kappa (GX M ℂ) m hu) = ⇑e := by
    funext z
    obtain ⟨x,rfl⟩ := (Primitive.globalComparison E U hU D hu m).surjective z
    rw [kappa_global E U hU D hu]
    unfold e
    rw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
    rfl
  exact he.symm ▸ e.bijective

theorem degree_one (z : OrderedCech.Comparison.Hc (GX M ℂ) U 1) :
    example_3_82_singular D 1 (proposition_3_81_good hu hU ℂ 1 z) =
      kappa (GX M ℂ) 1 hu z := by
  obtain ⟨x,rfl⟩ := (Primitive.example_3_84_global E U hU D hu).surjective z
  rw [← Primitive.example_3_84_singular E U hU D hu]
  exact (kappa_ordinary E U hU D hu 1 x).symm

end ANNS.ChapterII.LocalDeRham.ScalarDescent

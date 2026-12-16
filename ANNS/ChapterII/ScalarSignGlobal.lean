module

public import ANNS.ChapterII.ScalarSignTranslation
public import ANNS.ChapterII.PrimitiveOrdinary

/-! # ANNS II.3.82–84. Global Čech boundary and the scalar resolution give inverse maps. -/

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

abbrev deRham (m : ℕ) :=
  scalarOrdinary (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D m

abbrev viaFrame (m : ℕ) :=
  frameOrdinary (cocycle M 1) (flat M 1) (atlas M 1 E)
    (identityFrame (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)) m

theorem total_frame (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    globalTotalEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U hu m
        (viaFrame E m ((constantCohomology M m).symm (kappa (GX M ℂ) m hu z))) =
      Primitive.parallelTotal (cocycle M 1) (flat M 1) (atlas M 1 E) U
        (Primitive.nativeGood U hU) m (Primitive.constantH E U hU m z) := by
  unfold viaFrame
  rw [frame_good E U hU hu,OrderedCech.Parallel.goodComparison,AddEquiv.symm_trans_apply,
    AddEquiv.symm_apply_apply]
  exact LinearEquiv.apply_symm_apply _ _

theorem global_formula (m : ℕ) (z : OrderedCech.Comparison.Hc (GX M ℂ) U m) :
    Primitive.globalComparison E U hU D hu m
        (deRham E D m ((constantCohomology M m).symm (kappa (GX M ℂ) m hu z))) = z := by
  let t := viaFrame E m ((constantCohomology M m).symm (kappa (GX M ℂ) m hu z))
  have h := total_frame E U hU hu m z
  rw [global_translation E U D hu] at h
  change (Primitive.constantH E U hU m).symm
    ((Primitive.parallelTotal (cocycle M 1) (flat M 1) (atlas M 1 E) U (Primitive.nativeGood U hU) m).symm
      (globalGeneralTotalEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U m
        ((Primitive.toGlobal E U D hu m).symm (parallelForm E D m t)))) = _
  rw [h, LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem kappa_global (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    kappa (GX M ℂ) m hu (Primitive.globalComparison E U hU D hu m x) =
      constantCohomology M m ((deRham E D m).symm x) := by
  apply (constantCohomology M m).symm.injective
  apply (deRham E D m).injective
  apply (Primitive.globalComparison E U hU D hu m).injective
  rw [global_formula E U hU D hu,AddEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

theorem kappa_ordinary (m : ℕ) (x : ManifoldDeRham.Cohomology D m) :
    kappa (GX M ℂ) m hu (Primitive.globalComparison E U hU D hu m x) =
      example_3_82_singular D m (SmoothSingular.ordinaryPeriodCohomology D m x) := by
  let y := (deRham E D m).symm x
  have hy := (deRham E D m).apply_symm_apply x
  rw [kappa_global E U hU D hu]
  have he : constantsSingular (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D m y =
      SmoothSingular.ordinaryPeriodCohomology D m x :=
    (constantsSingular_period _ _ _ _ _ _ y).trans
      (congrArg (SmoothSingular.ordinaryPeriodCohomology D m) hy)
  rw [← he,example_3_82_singular,AddEquiv.trans_apply]
  apply congrArg (constantCohomology M m)
  exact ((constantsSingular (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D m).symm_apply_apply y).symm

end ANNS.ChapterII.LocalDeRham.ScalarDescent

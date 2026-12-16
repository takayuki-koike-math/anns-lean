module

public import ANNS.ChapterII.ScalarSignNerve
public import ANNS.ChapterII.PrimitiveGlobal

/-! # ANNS II.3.82–84. Transport of a class on the union to the top open. -/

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


variable (hu : iSup U = ⊤)

theorem frame_good (n : ℕ) (x : OrderedCech.Comparison.Hc (GX M ℂ) U n) :
    frameOrdinary (cocycle M 1) (flat M 1) (atlas M 1 E)
        (identityFrame (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)) n
        ((constantCohomology M n).symm (kappa (GX M ℂ) n hu x)) =
      (OrderedCech.Parallel.goodComparison (cocycle M 1) (flat M 1) (atlas M 1 E) U
        (Primitive.nativeGood U hU) hu n).symm
        (OrderedCech.Parallel.parallelEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U n
          (Primitive.constantH E U hU n x)) := by
  rw [← frame_formula,← kappa_natural (iso E (M := M)).hom hu x,
    constants_cohomology E U hU, Descent.example_3_83_good_compare _ _ _ U hu
      (Primitive.nativeGood U hU)]

open Bundle
variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hu : iSup U = ⊤)

def parallelForm (n : ℕ) :
    FlatPrimalDeRham.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) n ≃ₗ[ℂ]
      ManifoldDeRham.Cohomology D n :=
  scalarCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D n

theorem global_translation (n : ℕ)
    (x : FlatPrimalDeRham.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) n) :
    globalTotalEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U hu n x =
      globalGeneralTotalEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U n
        ((Primitive.toGlobal E U D hu n).symm (parallelForm E D n x)) := by
  let f := NativeOpenFlat.topCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) n
  obtain ⟨y,rfl⟩ := f.surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  erw [Descent.global_move]
  apply congrArg (globalGeneralTotalEquiv _ _ _ U n)
  apply (Primitive.toGlobal E U D hu n).injective
  rw [LinearEquiv.apply_symm_apply]
  have helper (W : Opens M) (h : W = ⊤)
      (v : NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) ⊤ n) :
      (show NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) W n ≃ₗ[ℂ]
        ManifoldDeRham.Cohomology D n by
        rw [h]
        exact topScalarCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E)
          (transitions M 1) D n)
        (Descent.moveTop (cocycle M 1) (flat M 1) (atlas M 1 E) W h n v) =
      parallelForm E D n (f v) := by
    subst W
    rfl
  exact helper (ambient U) hu _

end ANNS.ChapterII.LocalDeRham.ScalarDescent

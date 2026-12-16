module

public import ANNS.ChapterII.PeriodEdgeMap
public import ANNS.ChapterI.NativeIdentityPeriodDegreeZero

/-! # ANNS II.3.81–84. The horizontal edge evaluates to the same constant on every simplex. -/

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


open LocalDeRham.ScalarDescent
variable (hU : Good U)

theorem constant_value_on_simplices (m : ℕ) (z : cycles U ℂ m) :
    period U E D 0 m (parallelCycle E U hU m z).val.val =
      restriction (patches U) (subcomplex E M).ι 0 m
        (Integral.SmallSingular.constantCochain M (sets U) ℂ m z.val) := by
  funext t σ
  let T := Integral.SmallSingular.tupleOfSimplex M (sets U) t
    ((part (patches U) (subcomplex E M).ι t).app _ σ)
  let V := NativeCechForms.intersection U t
  let s := (intoOpen U E t).app _ σ
  have hs := simplexOfSubset_mem (E := E) (M := M) (U := (V : Set M)) s
  have he : (parallelCycle E U hU m z).val.val t =
      constantForm (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) V
        (Primitive.rankOne U m z.val T) :=
    constantCochain_apply (cocycle M 1) (flat M 1) (atlas M 1 E)
      (transitions M 1) U m (Primitive.rankOne U m z.val) T
  change openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
    D V (simplexOfSubset s) hs ((parallelCycle E U hU m z).val.val t) = z.val T
  rw [he,openSimplexPeriod_zero,constantForm_apply _ _ _ _ _ _ (hs _)]
  rfl

abbrev formTerms (p q : ℕ) := NativeCechForms.Cochain (atlas M 1 E) U q p

theorem constant_image (m : ℕ) (z : cycles U ℂ m) :
    (periodHom U E D).ambient (NativeCechFlat.parallelTotalCycle
        (cocycle M 1) (flat M 1) (atlas M 1 E) U m (parallelCycle E U hU m z)).val =
      single (Terms (smooth U E)) m 0 (restriction (patches U) (subcomplex E M).ι 0 m
        (Integral.SmallSingular.constantCochain M (sets U) ℂ m z.val)) := by
  change (periodHom U E D).ambient (single (formTerms U E) m 0
    (parallelCycle E U hU m z).val.val) = _
  rw [(periodHom U E D).ambient_single]
  exact congrArg (single (Terms (smooth U E)) m 0)
    (constant_value_on_simplices U E D hU m z)

end ANNS.ChapterII.CechPeriod

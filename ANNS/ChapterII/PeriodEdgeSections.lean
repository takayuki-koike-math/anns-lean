module

public import ANNS.ChapterII.PeriodEdgeVertex

/-! # ANNS II.3.81–84. Global sections on disconnected intersections on the singular edge. -/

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


abbrev SecC (m : ℕ) := OrderedCech.Comparison.A (GX M ℂ) U m

theorem section_image (m : ℕ) (a : SecC U m) (ha : d (GX M ℂ) U m a = 0) :
    period U E D 0 m (fromSections U E m a ha).val.val =
      restriction (patches U) (subcomplex E M).ι 0 m (SingularEdge.embed U ℂ m a) := by
  funext t σ
  let W := NativeCechForms.intersection U t
  let s := (intoOpen U E t).app _ σ
  have hs := simplexOfSubset_mem (E := E) (M := M) (U := (W : Set M)) s
  let x : W := ⟨(simplexOfSubset s).val SimplexCurrents.zeroPoint, hs _⟩
  let y := SingularEdge.point t ((part (patches U) (subcomplex E M).ι t).app _ σ)
  have he : x = y := Subtype.ext (simplex_vertex E W s)
  change openSimplexPeriod c₀ hc₀ A₀ ht₀ D W (simplexOfSubset s) hs
    ((fromSections U E m a ha).val.val t) = (a t).val y
  rw [openSimplexPeriod_zero,← he]
  exact point_value E W (a t) x

theorem section_ambient (m : ℕ) (a : SecC U m) (ha : d (GX M ℂ) U m a = 0) :
    (periodHom U E D).ambient (NativeCechFlat.parallelTotalCycle
      c₀ hc₀ A₀ U m (fromSections U E m a ha)).val =
    (restrictionHom (patches U) (subcomplex E M).ι).ambient (SingularEdge.cycle a ha).val := by
  change (periodHom U E D).ambient (single (formTerms U E) m 0
    (fromSections U E m a ha).val.val) =
    (restrictionHom (patches U) (subcomplex E M).ι).ambient (single (Terms (patches U)) m 0
      (SingularEdge.embed U ℂ m a))
  rw [(periodHom U E D).ambient_single,(restrictionHom _ _).ambient_single]
  exact congrArg (single (Terms (smooth U E)) m 0) (section_image U E D m a ha)

end ANNS.ChapterII.CechPeriod

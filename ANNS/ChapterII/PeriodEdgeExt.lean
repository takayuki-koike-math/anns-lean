module

public import ANNS.ChapterII.PeriodEdgeNaturality
public import ANNS.ChapterII.CechBaseSingular

/-! # ANNS II.3.81–84. Intrinsic pullback on Ext and the actual de Rham complex. -/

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

open BaseMap
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

theorem example_3_82_ext [ParacompactSpace M] (q : ℕ) (x : Hs (GX M ℂ) q) :
    (example_3_82_singular D q).symm x = SingularEdge.sheafMap M ℂ q x := by
  obtain ⟨z,rfl⟩ := (global_bijective (GX M ℂ) q).2 x
  rw [SingularEdge.sheafMap_global,← example_3_82_all E D]
  apply (example_3_82_singular D q).injective
  rw [AddEquiv.apply_symm_apply,← example_3_82_compare,AddEquiv.apply_symm_apply]

theorem example_3_82_pull (q : ℕ) (z : AlgebraicTopology.SingularCohomology M ℂ q) :
    pullConstant f ℂ q (example_3_82_singular D q z) =
      example_3_82_singular D' q (SingularEdge.ordinaryPull f ℂ q z) := by
  rw [← example_3_82_compare,← example_3_82_compare,pullConstant_global,
    example_3_82_natural E D D' f]

/-- Γ-acyclic smooth forms → derived modules → Ext. -/
def formsToExt (q : ℕ) : ManifoldDeRham.Cohomology D q ≃+ Hs (GX M ℂ) q :=
  (scalarOrdinary c₀ hc₀ A₀ ht₀ D q).symm.toAddEquiv.trans (constantCohomology M q)

theorem formsToExt_period (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    formsToExt E D q x = example_3_82_singular D q (ordinaryPeriodCohomology D q x) := by
  obtain ⟨z,rfl⟩ := (scalarOrdinary c₀ hc₀ A₀ ht₀ D q).surjective x
  have e := formula86_period c₀ hc₀ A₀ ht₀ D q (scalarOrdinary c₀ hc₀ A₀ ht₀ D q z)
  rw [← formula86_forms_apply,LinearEquiv.symm_apply_apply,formula86_forms_apply] at e
  change constantCohomology M q ((scalarOrdinary c₀ hc₀ A₀ ht₀ D q).symm _) =
    constantCohomology M q ((constantsSingular c₀ hc₀ A₀ ht₀ D q).symm _)
  rw [LinearEquiv.symm_apply_apply,← e,LinearEquiv.symm_apply_apply]

theorem formsToExt_pull (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    pullConstant f ℂ q (formsToExt E D q x) =
      formsToExt B D' q (ManifoldDeRham.pullback D D' f hf q x) := by
  rw [formsToExt_period,formsToExt_period,example_3_82_pull E D D' f,period_natural E D D' f hf]

theorem formsToExt_cover (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    globalMap (GX M ℂ) q (fromForms E D q x) = formsToExt E D q x := by
  rw [formsToExt_period,← example_3_82_compare]
  rfl

end ANNS.ChapterII.CechPeriod

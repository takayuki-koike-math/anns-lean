module

public import ANNS.ChapterII.PrimitiveCoverEntry
public import ANNS.ChapterII.PeriodEdgeExt

/-! # ANNS II.3.83–84. Compute the edge map in every degree without a hypothesis on the intersections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.Cover

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open LocalDeRham ScalarDescent OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive

open Bundle CechPeriod
variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hu : iSup U = ⊤)

theorem parallel_class (m : ℕ) (z : A (GX M ℂ) U m) (hz : d (GX M ℂ) U m z = 0) :
    hm U (iso E (M := M)).hom m (cl z hz) = classes c₀ hc₀ A₀ U m (cycle E U m z hz) := by
  rw [cl_cm]
  exact cl_eq_mk _ _ _ (isClosed c₀ hc₀ A₀ U m (cycle E U m z hz))
    ((bundleCochains c₀ hc₀ A₀ U m).apply_symm_apply _).symm

theorem all_degrees (m : ℕ) (z : A (GX M ℂ) U m) (hz : d (GX M ℂ) U m z = 0) :
    globalGeneralTotalEquiv c₀ hc₀ A₀ U m ((toGlobal E U D hu m).symm
        ((formsToExt E D m).symm (kappa (GX M ℂ) m hu (cl z hz)))) =
      Descent.totalClass c₀ hc₀ A₀ U m (parallelTotalCycle c₀ hc₀ A₀ U m (cycle E U m z hz)) := by
  change globalGeneralTotalEquiv c₀ hc₀ A₀ U m ((toGlobal E U D hu m).symm
    (parallelForm E D m (viaFrame E m
      ((constantCohomology M m).symm (kappa (GX M ℂ) m hu (cl z hz)))))) = _
  rw [← global_translation,viaFrame,← frame_formula,← kappa_natural (iso E (M := M)).hom hu,
    parallel_class]
  exact Descent.parallel_edge _ _ _ U hu m _

end ANNS.ChapterII.Primitive.Cover

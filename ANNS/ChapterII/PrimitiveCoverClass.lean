module

public import ANNS.ChapterII.PrimitiveCoverEdge
public import ANNS.ChapterII.PrimitiveCoverTotal
public import ANNS.ChapterII.PrimitiveCoverPair

/-! # ANNS II.3.83–84. The comparison on an arbitrary cover is characterized by differences of primitives. -/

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

variable (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)

theorem example_3_84_cover (a : ScalarForm E U) :
    formsToExt E D 1 (toGlobal E U D hu 1 (ScalarClass E U a)) =
        kappa (GX M ℂ) 1 hu (cl z hz) ↔
      ∃ f : Functions E U, Represents E U a z f := by
  rw [← (formsToExt E D 1).symm.injective.eq_iff,AddEquiv.symm_apply_apply,
    ← (toGlobal E U D hu 1).symm.injective.eq_iff,LinearEquiv.symm_apply_apply,
    ← (globalGeneralTotalEquiv c₀ hc₀ A₀ U 1).injective.eq_iff,all_degrees,total_iff]
  exact exists_congr fun f ↦ and_congr Iff.rfl (jump_iff E U z hz f)

theorem example_3_84_partition_cover :
    ∃ (a : ScalarForm E U) (f : Functions E U), IsWeighted E U z f ∧
      Represents E U a z f ∧ formsToExt E D 1 (toGlobal E U D hu 1 (ScalarClass E U a)) =
        kappa (GX M ℂ) 1 hu (cl z hz) := by
  let w := cycle E U 1 z hz
  refine ⟨glued c₀ hc₀ A₀ U w,weighted c₀ hc₀ A₀ U w,weighted_glued E U z hz,
    represents_glued E U z hz,?_⟩
  exact (example_3_84_cover E U D hu z hz _).mpr ⟨_,represents_glued E U z hz⟩

end ANNS.ChapterII.Primitive.Cover

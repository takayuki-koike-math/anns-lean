module

public import ANNS.ChapterII.ParallelLinearSystem

/-! # ANNS II.3.65, II.3.73, II.3.83. Linear morphisms of local systems in parallel sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M}
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (a : Arrows hc hd A D f)

def component (U : Opens M) :
    Parallel.sectionGroup c hc A U →ₗ[ℂ] Parallel.sectionGroup d hd D (pre f U) :=
  (sections hd D _).toLinearMap.comp
    ((a.hom.app (op U)).hom.comp (sections hc A U).symm.toLinearMap)

theorem component_apply (U : Opens M) (z : (system hc A).obj.obj (op U)) :
    component hc hd A D a U (sections hc A U z) =
      sections hd D (pre f U) (a.hom.app (op U) z) :=
  congrArg (fun w ↦ sections hd D (pre f U) (a.hom.app (op U) w))
    ((sections hc A U).symm_apply_apply z)

theorem component_restrict {U V : Opens M} (i : V ≤ U) (z : Parallel.sectionGroup c hc A U) :
    component hc hd A D a V (Parallel.restriction c hc A i z) =
      Parallel.restriction d hd D (Comparison.BaseMap.mono f i) (component hc hd A D a U z) := by
  obtain ⟨s,rfl⟩ := (sections hc A U).surjective z
  rw [← sections_restrict,component_apply,component_apply,← sections_restrict]
  exact congrArg (sections hd D (pre f V)) (ConcreteCategory.congr_hom
    (a.hom.naturality (homOfLE i).op) s)

theorem arrows_ext {b : Arrows hc hd A D f}
    (h : ∀ U z, component hc hd A D a U z = component hc hd A D b U z) : a = b := by
  ext U z
  apply (sections hd D (pre f U.unop)).injective
  exact (component_apply hc hd A D a _ z).symm.trans
    ((h _ _).trans (component_apply hc hd A D b _ z))

theorem component_at {U V : Opens M} (i : V ≤ U)
    (z : Parallel.sectionGroup c hc A U) {y : N} (hy : f y ∈ V) :
    value hd D (pre f V) y (component hc hd A D a V (Parallel.restriction c hc A i z)) =
      value hd D (pre f U) y (component hc hd A D a U z) := by
  rw [component_restrict]
  exact value_restrict hd D _ _ hy

end ANNS.ChapterII.LocalDeRham.LinearPull

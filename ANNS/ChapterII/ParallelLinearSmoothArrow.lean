module

public import ANNS.ChapterII.ParallelLinearUnderlying

/-! # ANNS II.3.65, II.3.73, II.3.83. The geometric pullback induces the given sheaf morphism in degree zero. -/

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
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


theorem smooth_transport (U : Opens M) (z : Parallel.sectionGroup c hc A U) :
    transport P hc hd A D U z = onOpen P hc hd A D hf U z := by
  apply value_ext hd D
  intro y hy
  rw [transport_value _ _ _ _ _ _ hy]
  refine Eq.trans ?_ (onOpen_eval P hc hd A D hf z hy Fin.elim0).symm
  exact congrArg (fun v ↦ P.val y (show Fin r → ℂ from z.val.val (f y) v)) (Subsingleton.elim _ _)

theorem underlying_arrow :
    underlying hc hd A D (arrow P hc hd A D) = parallel P hc hd A D hf := by
  ext U z
  exact (component_arrow P hc hd A D U.unop z).trans (smooth_transport P hc hd A D hf _ z)

theorem onLocalSystem :
    (diagram P hc hd A D hf).onLocalSystem = arrow P hc hd A D := by
  apply arrows_ext hc hd A D
  intro U z
  rw [component_arrow,smooth_transport P hc hd A D hf]
  obtain ⟨s,rfl⟩ := (sections hc A U).surjective z
  rw [component_apply]
  apply Subtype.ext
  unfold onOpen
  rw [parallel_apply]
  exact congrArg Subtype.val ((diagram P hc hd A D hf).onLocalSystem_apply U s)

theorem parallel_recover (a : Arrows hc hd A D f) :
    parallel (recover hc hd A D a) hc hd A D hf = underlying hc hd A D a := by
  rw [← underlying_arrow,arrow_recover]

theorem onLocalSystem_recover (a : Arrows hc hd A D f) :
    (diagram (recover hc hd A D a) hc hd A D hf).onLocalSystem = a := by
  rw [onLocalSystem,arrow_recover]

end ANNS.ChapterII.LocalDeRham.LinearPull

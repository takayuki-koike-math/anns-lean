module

public import ANNS.ChapterII.ParallelLinearComponents

/-! # ANNS II.3.65, II.3.73, II.3.83. Reconstruct the unique linear map of fibers from a sheaf morphism. -/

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

theorem same_value {U V : Opens M} (z : Parallel.sectionGroup c hc A U)
    (w : Parallel.sectionGroup c hc A V) {y : N} (hu : f y ∈ U) (hv : f y ∈ V)
    (h : value hc A U (f y) z = value hc A V (f y) w) :
    value hd D (pre f U) y (component hc hd A D a U z) =
      value hd D (pre f V) y (component hc hd A D a V w) := by
  obtain ⟨W,hw,i,hW⟩ := shrink E (U ⊓ V) (f y) ⟨hu,hv⟩
  have e : Parallel.restriction c hc A (i.trans inf_le_left) z =
      Parallel.restriction c hc A (i.trans inf_le_right) w := by
    apply value_injective hc A hw
    rwa [value_restrict _ _ _ _ hw,value_restrict _ _ _ _ hw]
  rw [← component_at hc hd A D a (i.trans inf_le_left) z hw,
    ← component_at hc hd A D a (i.trans inf_le_right) w hw,e]

theorem exists_fiber (y : N) : ∃ t : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ),
    ∀ (U : Opens M), f y ∈ U → ∀ z : Parallel.sectionGroup c hc A U,
      t (value hc A U (f y) z) = value hd D (pre f U) y (component hc hd A D a U z) := by
  obtain ⟨V,hv,_,hV⟩ := shrink E ⊤ (f y) trivial
  refine ⟨(value hd D (pre f V) y).comp
    ((component hc hd A D a V).comp (valueEquiv hc A hv).symm.toLinearMap),?_⟩
  intro U hu z
  exact same_value hc hd A D a ((valueEquiv hc A hv).symm (value hc A U (f y) z)) z
    hv hu ((valueEquiv hc A hv).apply_symm_apply _)

def fiber (y : N) : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
  (exists_fiber hc hd A D a y).choose

theorem fiber_apply {U : Opens M} {y : N} (hy : f y ∈ U) (z : Parallel.sectionGroup c hc A U) :
    fiber hc hd A D a y (value hc A U (f y) z) =
      value hd D (pre f U) y (component hc hd A D a U z) :=
  (exists_fiber hc hd A D a y).choose_spec U hy z

theorem fiber_ext {b : Arrows hc hd A D f} (h : ∀ y, fiber hc hd A D a y = fiber hc hd A D b y) :
    a = b := by
  apply arrows_ext hc hd A D a
  intro U z
  apply Subtype.ext
  apply Open.ext D
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Subsingleton.elim v Fin.elim0]
  exact (fiber_apply hc hd A D a (y := y) (U := U) hy z).symm.trans
    ((DFunLike.congr_fun (h y) _).trans (fiber_apply hc hd A D b (y := y) (U := U) hy z))

end ANNS.ChapterII.LocalDeRham.LinearPull

module

public import ANNS.ChapterII.ParallelLinearTransport
public import ANNS.ChapterII.ParallelLinearRecover

/-! # ANNS II.3.65, II.3.73, II.3.83. Induced arrow of complex vector sheaves over a continuous map. -/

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

/-- The map on actual vector-valued sheaves, before imposing any smoothness on the base map. -/
def linearArrow (U : Opens M) :
    (system hc A).obj.obj (op U) →ₗ[ℂ] (system hd D).obj.obj (op (pre f U)) :=
  (sections hd D _).symm.toLinearMap.comp
    ((transport P hc hd A D U).comp (sections hc A U).toLinearMap)

theorem linearArrow_apply (U : Opens M) (z : (system hc A).obj.obj (op U)) :
    sections hd D _ (linearArrow P hc hd A D U z) =
      transport P hc hd A D U (sections hc A U z) :=
  (sections hd D _).apply_symm_apply _

theorem linearArrow_natural {U V : Opens M} (i : V ≤ U) (z : (system hc A).obj.obj (op U)) :
    linearArrow P hc hd A D V ((system hc A).obj.map (homOfLE i).op z) =
      (system hd D).obj.map (homOfLE (Comparison.BaseMap.mono f i)).op
        (linearArrow P hc hd A D U z) := by
  apply (sections hd D (pre f V)).injective
  rw [sections_restrict,linearArrow_apply,linearArrow_apply,sections_restrict,transport_restrict]

def arrow : Arrows hc hd A D f where
  hom := {
    app := fun U ↦ Diagram.Along.bundledLinear (V := (system hc A).obj.obj U)
      (W := (system hd D).obj.obj (op (pre f U.unop))) (linearArrow P hc hd A D U.unop)
    naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _ (linearArrow_natural P hc hd A D i.unop.le) }

theorem component_arrow (U : Opens M) (z : Parallel.sectionGroup c hc A U) :
    component hc hd A D (arrow P hc hd A D) U z = transport P hc hd A D U z := by
  obtain ⟨u,rfl⟩ := (sections hc A U).surjective z
  rw [component_apply]
  exact linearArrow_apply P hc hd A D U u

end ANNS.ChapterII.LocalDeRham.LinearPull

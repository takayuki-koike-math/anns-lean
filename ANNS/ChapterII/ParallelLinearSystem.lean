module

public import ANNS.ChapterII.LocalDRPullLinear
public import ANNS.ChapterII.ParallelLinearValues

/-! # ANNS II.3.65, II.3.73, II.3.83. Local systems as actual sheaves of complex vector spaces. -/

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

abbrev system := Vector.sheaf M (flatSheaf c hc A)

def sections (U : Opens M) : (system hc A).obj.obj (op U) ≃ₗ[ℂ] Parallel.sectionGroup c hc A U :=
  (forms c hc A).closedEquiv U

theorem sections_restrict {U V : Opens M} (i : V ≤ U) (z : (system hc A).obj.obj (op U)) :
    sections hc A V ((system hc A).obj.map (homOfLE i).op z) =
      Parallel.restriction c hc A i (sections hc A U z) :=
  parallelSections_res c hc A i z

theorem sections_val {U : Opens M} (z : (system hc A).obj.obj (op U)) :
    (sections hc A U z).val = (forms c hc A).value z := rfl

abbrev Arrows (f : N ⟶ M) :=
  system hc A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).obj (system hd D)

end ANNS.ChapterII.LocalDeRham.LinearPull

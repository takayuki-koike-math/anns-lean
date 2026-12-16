module

public import ANNS.ChapterII.RelativeCurrents
public import ANNS.ChapterII.FamilyMVSequence

/-! # ANNS II.3.73–74. The full compact support sequence for geometric currents. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open CompactMV
namespace Relative
variable {U V : Opens M}

theorem proposition_3_74_currents (h : U ⊔ V = ⊤) :
    Function.Injective (fun x : Hcurr c hc A (U ⊓ V) 0 ↦
      ((currents c hc A).extend (inf_le_left : U ⊓ V ≤ U) 0 x,
        (currents c hc A).extend (inf_le_right : U ⊓ V ≤ V) 0 x)) ∧
    ∀ q : ℕ,
    (∀ (x : Hcurr c hc A U q) (y : Hcurr c hc A V q),
      extendCurr c hc A U q x = extendCurr c hc A V q y ↔
      ∃ a : Hcurr c hc A (U ⊓ V) q, (currents c hc A).extend inf_le_left q a = x ∧
        (currents c hc A).extend inf_le_right q a = y) ∧
    (∀ z : CompactGeometric c hc A q, currBoundary c hc A O K h q z = 0 ↔
      ∃ (x : Hcurr c hc A U q) (y : Hcurr c hc A V q),
        extendCurr c hc A U q x - extendCurr c hc A V q y = z) ∧
    (∀ a : Hcurr c hc A (U ⊓ V) (q+1),
      (currents c hc A).extend (inf_le_left : U ⊓ V ≤ U) (q+1) a = 0 ∧
      (currents c hc A).extend (inf_le_right : U ⊓ V ≤ V) (q+1) a = 0 ↔
      ∃ z, currBoundary c hc A O K h q z = a) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  exact (currents c hc A).sequence (G := fun q ↦ ↥(CompactGeometric c hc A q))
    (currents_resolution c hc A O K) (topCurr c hc A) (extendCurr c hc A) h
    (currBoundary c hc A O K h) (topCurr_extend c hc A) (currBoundary_top c hc A O K h)

end Relative

end ANNS.ChapterII.LocalDeRham

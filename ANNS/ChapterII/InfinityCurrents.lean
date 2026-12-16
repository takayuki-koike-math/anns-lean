module

public import ANNS.ChapterII.InfinityCoefficients
public import ANNS.ChapterII.LocalDRForgetCurrents
public import ANNS.ChapterII.OpenMVIntegration

/-! # ANNS II.3.72–73. The sequence at infinity for signed currents on the LF test space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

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

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}
open CompactSequence (outside reverse)

abbrev CurrentsAtInfinity (q : ℕ) := (currents c hc A).AtInfinity q

def currentsAtInfinity (q : ℕ) :
    EndH (flatSheaf c hc A) q ≃ₗ[ℂ] CurrentsAtInfinity c hc A q :=
  (currents c hc A).endCompare (currents_resolution c hc A O K) q

def currentGerm (q : ℕ) :
    Geometric c hc A K q →ₗ[ℂ] CurrentsAtInfinity c hc A q :=
  ((currents c hc A).germ q).comp (currentComparison c hc A K q).symm.toLinearMap

def currentBoundary (q : ℕ) :
    CurrentsAtInfinity c hc A q →ₗ[ℂ] CompactGeometric c hc A (q+1) :=
  (compactCurrentComparison c hc A (q+1)).symm.toLinearMap.comp
    ((currents c hc A).endBoundary (currents_resolution c hc A O K) q)

theorem currentGerm_compare (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    currentGerm c hc A K q (example_3_65_currents c hc A O K q x) =
      currentsAtInfinity c hc A O K q (toEnd q x) := by
  change (currents c hc A).germ q ((currentComparison c hc A K q).symm
    (currentComparison c hc A K q (ordinaryCurrent c hc A O K q x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ((currents c hc A).germ_compare (currents_resolution c hc A O K) q x).symm

theorem currentBoundary_compare (q : ℕ) (y : EndH (flatSheaf c hc A) q) :
    currentBoundary c hc A O K q (currentsAtInfinity c hc A O K q y) =
      example_3_73_currents c hc A O K (q+1) (endConnecting q y) :=
  congrArg (compactCurrentComparison c hc A (q+1)).symm
    ((currents c hc A).endBoundary_compare (currents_resolution c hc A O K) q y)

theorem currentsAtInfinity_independent (L : CompactExhaustion M) (q : ℕ) :
    currentsAtInfinity c hc A O K q = currentsAtInfinity c hc A O L q := by
  unfold currentsAtInfinity
  have e := integration_independent c hc A O K L
  congr 1

theorem currentBoundary_unique (O' : OrientedAtlasIntegral.OrientedCover A.chart)
    (L : CompactExhaustion M) (q : ℕ) :
    currentBoundary c hc A O K q = currentBoundary c hc A O' L q := by
  rw [currentBoundary,currentBoundary,(currents c hc A).endBoundary_unique
    (currents_resolution c hc A O K) (currents_resolution c hc A O' L)]

end ANNS.ChapterII.LocalDeRham.OpenFlat

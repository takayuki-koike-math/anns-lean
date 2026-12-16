module

public import ANNS.ChapterII.RelativeForms
public import ANNS.ChapterII.LocalDRFormula73

/-! # ANNS II.3.73–74. Compactly supported geometric currents on opens and the top open. -/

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

abbrev Hcurr (U : Opens M) (q : ℕ) := (currents c hc A).On U q

def sheafCurrents (U : Opens M) (q : ℕ) :
    (Hs (withinOpen U) q).obj (flatSheaf c hc A) ≃ₗ[ℂ] Hcurr c hc A U q :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  (currents c hc A).relative (currents_resolution c hc A O K) U q

def topCurr (q : ℕ) : Hcurr c hc A ⊤ q ≃ₗ[ℂ] CompactGeometric c hc A q :=
  (LinearEquiv.ofBijective ((currents c hc A).extendTop ⊤ q)
    ((currents c hc A).extendTop_bijective q)).trans (compactCurrentComparison c hc A q).symm

def extendCurr (U : Opens M) (q : ℕ) : Hcurr c hc A U q →ₗ[ℂ] CompactGeometric c hc A q :=
  (compactCurrentComparison c hc A q).symm.toLinearMap.comp ((currents c hc A).extendTop U q)

def currBoundary (h : U ⊔ V = ⊤) (q : ℕ) :
    CompactGeometric c hc A q →ₗ[ℂ] Hcurr c hc A (U ⊓ V) (q+1) :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  ((currents c hc A).boundary (currents_resolution c hc A O K) h q).comp
    (topCurr c hc A q).symm.toLinearMap

theorem topCurr_extend (U : Opens M) (q : ℕ) (x : Hcurr c hc A U q) :
    topCurr c hc A q ((currents c hc A).extend le_top q x) =
      extendCurr c hc A U q x :=
  congrArg (compactCurrentComparison c hc A q).symm
    ((currents c hc A).extendTop_extend le_top q x)

theorem currBoundary_top [LocallyCompactSpace M] (h : U ⊔ V = ⊤) (q : ℕ)
    (x : Hcurr c hc A ⊤ q) :
    currBoundary c hc A O K h q (topCurr c hc A q x) =
      (currents c hc A).connecting (currents_resolution c hc A O K) h q x := by
  rw [currBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

end Relative

end ANNS.ChapterII.LocalDeRham

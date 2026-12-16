module

public import ANNS.ChapterII.InfinityCurrentSequence

/-! # ANNS II.3.72–73. A current class has a compactly supported representative iff it vanishes off a compact set. -/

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

def restrictCurrent (U : Opens M) (q : ℕ) :
    Geometric c hc A K q →ₗ[ℂ] (currents c hc A).OpenCohomology U q :=
  ((currents c hc A).openRestrict (le_top : U ≤ ⊤) q).comp
    (currentComparison c hc A K q).symm.toLinearMap

theorem restrictCurrent_compare (U : Opens M) (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    restrictCurrent c hc A K U q (example_3_65_currents c hc A O K q x) =
      localCurrent c hc A O K U q (globalRes U q x) := by
  rw [localCurrent_global]
  change (currents c hc A).openRestrict (le_top : U ≤ ⊤) q
    ((currentComparison c hc A K q).symm (currentComparison c hc A K q _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

include O in
theorem compact_currents_iff (q : ℕ) (x : Geometric c hc A K q) :
    (∃ z, forgetCurrents c hc A K q z = x) ↔
      ∃ C : Compacts M, restrictCurrent c hc A K (outside C) q x = 0 := by
  have he := ((proposition_3_72_currents c hc A O K).2 q).1 x
  exact he.symm.trans ((currents c hc A).germ_vanishes q
    ((currentComparison c hc A K q).symm x))

theorem currentGerm_eq (C : Compacts M) (q : ℕ) (x : Geometric c hc A K q) :
    currentGerm c hc A K q x =
      (currents c hc A).endLeg C q (restrictCurrent c hc A K (outside C) q x) :=
  (currents c hc A).germ_eq C q ((currentComparison c hc A K q).symm x)

end ANNS.ChapterII.LocalDeRham.OpenFlat

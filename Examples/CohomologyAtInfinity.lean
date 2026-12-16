import ANNS.ChapterII.InfinityFormSequence
import ANNS.ChapterII.InfinityCurrentCriterion
import ANNS.ChapterII.InfinityIntegration

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open LocalDeRham LocalDeRham.OpenFlat NativeFixedIntegration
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
open SheafModules.CompactSequence (outside)
set_option maxRecDepth 4096
variable {U V W : Opens M}

-- A compact lift exists precisely when the class dies outside some compact set.
example (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    (∃ y, forgetForms c hc A q y = x) ↔
    ∃ C : Compacts M, NativeOpenFlat.cohomologyRestriction c hc A (outside C) ⊤ le_top q
      ((NativeOpenFlat.topCohomologyEquiv c hc A q).symm x) = 0 :=
  compact_forms_iff c hc A q x

-- Integrate an ordinary representative of a germ on the given complement.
example (C : Compacts M) (q : ℕ) (x : NativeOpenFlat.Cohomology c hc A (outside C) q) :
    integrationAtInfinity c hc A O K q (formLeg c hc A C q x) =
      (currents c hc A).endLeg C q (integrationNonnegativeCohomology c hc A O K (outside C) q x) :=
  integrationAtInfinity_leg c hc A O K C q x

-- The connecting homomorphism has the same sign for the two models.
example (q : ℕ) (x : FormsAtInfinity c hc A q) :
    formula73 c hc A O K (q+1) (formBoundary c hc A q x) =
      currentBoundary c hc A O K q (integrationAtInfinity c hc A O K q x) :=
  integration_endBoundary c hc A O K q x

example (q : ℕ) (x : CurrentsAtInfinity c hc A q) :
    currentBoundary c hc A O K q x = 0 ↔ ∃ y, currentGerm c hc A K q y = x :=
  ((proposition_3_72_currents c hc A O K).2 q).2.1 x

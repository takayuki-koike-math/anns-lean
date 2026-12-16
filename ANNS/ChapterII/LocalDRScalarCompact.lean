module

public import ANNS.ChapterII.LocalDRScalarSupport
public import ANNS.ChapterII.LocalDRLine

/-! # ANNS II.3.65, II.3.73. The compact de Rham complex with the fixed scalar frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (L : CompactExhaustion M)

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def scalarCompactEquiv (q : ℕ) : CompactDeRham c hc A q ≃ₗ[ℂ]
    ManifoldCompactDeRham.Cohomology D L q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun p ↦ ↥(Forms.compact A p)) (fun p ↦ ManifoldCompactDeRham.Space D L p)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (compactD c hc A) (compactD_square c hc A)
    (ManifoldCompactDeRham.d D L) (ManifoldCompactDeRham.d_square D L)
    (scalarCompactForms c hc A ht D L) (scalarCompactForms_d c hc A ht D L) q

def scalarCompact (q : ℕ) :
    (Hc M q).obj (constants M) ≃ₗ[ℂ] ManifoldCompactDeRham.Cohomology D L q :=
  (frameCompact c hc A (identityFrame c hc A ht) q).trans
    (scalarCompactEquiv c hc A ht D L q)

end ANNS.ChapterII.LocalDeRham

module

public import ANNS.ChapterII.RelativeBidual

/-! # ANNS II.3.73–74. The comparison on actual zero extensions of compactly supported tests. -/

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
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open CompactMV
namespace Relative

variable {U V : Opens M}

local notation "A₁" => dualCenters c hc A
local notation "Γ₁" => (CousinData.Cocycle.nativeConnection
  (CousinData.Cocycle.dualLinearCocycle (r := r) c hc) (CousinData.Cocycle.dualLinearCocycle_flat c hc) A₁)
local notation "hΓ₁" => (CousinData.Cocycle.nativeConnection_parallel
  (CousinData.Cocycle.dualLinearCocycle (r := r) c hc) (CousinData.Cocycle.dualLinearCocycle_flat c hc) A₁)

attribute [local instance] openTestAdd openTestModule

def testIncl (i : U ≤ V) (p : ℕ) : test c hc A U p →ₗ[ℂ] test c hc A V p :=
  (((A₁).formCover (Fin p)).openInclusion U V i).toLinearMap

omit [SigmaCompactSpace M] in
theorem testIncl_d (i : U ≤ V) (p : ℕ) (s : test c hc A U p) :
    testIncl c hc A i (p+1) (testD c hc A U p s) =
      testD c hc A V p (testIncl c hc A i p s) :=
  (BundleConnection.openTestD_inclusion A₁ Γ₁ U V i p s).symm

def extendTests (i : U ≤ V) (q : ℕ) :
    testH c hc A U q →ₗ[ℂ] testH c hc A V q :=
  NonnegativeCohomology.cohomologyMap (testD c hc A U)
    (NativeOpenCompact.d_square A₁ Γ₁ hΓ₁ U)
    (testD c hc A V) (NativeOpenCompact.d_square A₁ Γ₁ hΓ₁ V)
    (testIncl c hc A i) (testIncl_d c hc A i) q

theorem fromTests_extend (i : U ≤ V) (q : ℕ) (x : testH c hc A U q) :
    fromTests c hc A V q (extendTests c hc A i q x) =
      (forms c hc A).extend i q (fromTests c hc A U q x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem bidual_extend (U : Opens M) (q : ℕ) (x : testH c hc A U q) :
    bidualComparison c hc A q (extendTests c hc A (le_top : U ≤ ⊤) q x) =
      extendForms c hc A U q (fromTests c hc A U q x) := by
  rw [← fromTests_top,fromTests_extend,topForms_extend]

end Relative

end ANNS.ChapterII.LocalDeRham

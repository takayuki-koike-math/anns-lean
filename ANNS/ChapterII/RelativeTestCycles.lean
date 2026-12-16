module

public import ANNS.ChapterII.RelativeTestInclusion

/-! # ANNS II.3.73–74. Cocycles in the test and form models on opens. -/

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

abbrev testCycles (U : Opens M) (p : ℕ) :=
  NonnegativeCohomology.cycles (C := test c hc A U) (testD c hc A U) p

def testClass (U : Opens M) (p : ℕ) : testCycles c hc A U p →ₗ[ℂ] testH c hc A U p :=
  NonnegativeCohomology.classOf _ (NativeOpenCompact.d_square A₁ Γ₁ hΓ₁ U) p

omit [SigmaCompactSpace M] in
theorem testClass_surjective (U : Opens M) (p : ℕ) :
    Function.Surjective (testClass c hc A U p) :=
  (NonnegativeCohomology.boundaries _ (NativeOpenCompact.d_square A₁ Γ₁ hΓ₁ U) p).mkQ_surjective

def testCycle (U : Opens M) (p : ℕ) (z : testCycles c hc A U p) :
    (forms c hc A).relCycles U p :=
  NonnegativeCohomology.cyclesMap (testD c hc A U) ((forms c hc A).δs (withinOpen U))
    (fun i ↦ (testTerm c hc A U i).toLinearMap) (testTerm_d c hc A U) p z

def testCycleTop (U : Opens M) (p : ℕ) (z : testCycles c hc A U p) :
    (forms c hc A).relCycles ⊤ p :=
  NonnegativeCohomology.cyclesMap ((forms c hc A).δs (withinOpen U))
    ((forms c hc A).δs (withinOpen ⊤)) ((forms c hc A).enlarge (Diagram.openInclusion le_top))
    ((forms c hc A).enlarge_d (Diagram.openInclusion le_top)) p (testCycle c hc A U p z)

theorem fromTests_class (U : Opens M) (p : ℕ) (z : testCycles c hc A U p) :
    fromTests c hc A U p (testClass c hc A U p z) =
      (forms c hc A).relClass U p (testCycle c hc A U p z) := rfl

theorem fromTests_classTop (U : Opens M) (p : ℕ) (z : testCycles c hc A U p) :
    (forms c hc A).extend le_top p (fromTests c hc A U p (testClass c hc A U p z)) =
      (forms c hc A).relClass ⊤ p (testCycleTop c hc A U p z) := rfl

end Relative

end ANNS.ChapterII.LocalDeRham

module

public import ANNS.ChapterII.RelativeTests

/-! # ANNS II.3.73–74. The dual-valued test complex recovers compactly supported cohomology on each open. -/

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

local instance openTestAdd (U : Opens M) : ∀ p, AddCommGroup (test c hc A U p) :=
  fun _ ↦ inferInstance
local instance openTestModule (U : Opens M) : ∀ p, Module ℂ (test c hc A U p) :=
  fun _ ↦ inferInstance

abbrev testD (U : Opens M) := NativeOpenCompact.d A₁ Γ₁ U

theorem testTerm_d (U : Opens M) (p : ℕ) (s : test c hc A U p) :
    testTerm c hc A U (p+1) (testD c hc A U p s) =
      (forms c hc A).δs (withinOpen U) p (testTerm c hc A U p s) := by
  apply Subtype.ext
  apply (Open.globalEquiv A (p+1)).injective
  refine Eq.trans ?_ (Open.globalEquiv_d A (c.nativePrimalConnection hc A)
    (globalTest c hc A p s.val)).symm
  exact c.fromBidualForms_d hc A p s.val

abbrev testH (U : Opens M) (p : ℕ) := NativeOpenCompact.Cohomology A₁ Γ₁ hΓ₁ U p

def fromTests (U : Opens M) (q : ℕ) :
    testH c hc A U q ≃ₗ[ℂ] HdR c hc A U q :=
  @NonnegativeCohomology.cohomologyEquiv
    (test c hc A U) (fun i ↦ ↥((forms c hc A).Term (withinOpen U) i))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (testD c hc A U) (NativeOpenCompact.d_square A₁ Γ₁ hΓ₁ U)
    ((forms c hc A).δs (withinOpen U)) ((forms c hc A).sqs (withinOpen U))
    (testTerm c hc A U) (testTerm_d c hc A U) q

def sheafTests (U : Opens M) (q : ℕ) :
    (Hs (withinOpen U) q).obj (flatSheaf c hc A) ≃ₗ[ℂ] testH c hc A U q :=
  (sheafForms c hc A U q).trans (fromTests c hc A U q).symm

theorem fromTests_top (q : ℕ) (x : testH c hc A ⊤ q) :
    topForms c hc A q (fromTests c hc A ⊤ q x) = bidualComparison c hc A q x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Relative

end ANNS.ChapterII.LocalDeRham

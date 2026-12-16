module

public import ANNS.ChapterII.RelativeTestCycles
public import ANNS.ChapterII.RelativeTestBoundary

/-! # ANNS II.3.73–74. Identify the compact boundary with the Chapter I sequence on the dual bundle. -/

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

abbrev testBoundary (U V : Opens M) (q : ℕ) := TestMV.boundary A₁ Γ₁ hΓ₁ U V q

/-- The anti-diagonal/sum convention of Chapter I is carried to the diagonal/difference
convention by negating the V-component of a lift. The boundary itself has no sign change. -/
theorem test_boundary_class (h : U ⊔ V = ⊤) (q : ℕ)
    (a : testCycles c hc A (U ⊔ V) q) :
    formsBoundary c hc A h q
      (extendForms c hc A (U ⊔ V) q (fromTests c hc A (U ⊔ V) q (testClass c hc A _ q a))) =
      fromTests c hc A (U ⊓ V) (q+1)
        (testBoundary c hc A U V q (testClass c hc A _ q a)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨u,v,z,he,hu,hv,hz⟩ := TestMV.boundary_rep A₁ Γ₁ hΓ₁ U V q a
  have eq : testBoundary c hc A U V q (testClass c hc A _ q a) =
      testClass c hc A (U ⊓ V) (q+1) z := hz
  rw [eq,← topForms_extend,formsBoundary_top,fromTests_classTop,fromTests_class]
  refine (forms c hc A).connecting_class (forms_resolution c hc A) h q _
    (testTerm c hc A U q u) (testTerm c hc A V q v) ?_ _ ?_ ?_
  · exact (map_sub (globalTest c hc A q) u.val v.val).symm.trans
      (congrArg (globalTest c hc A q) he)
  · exact (congrArg (globalTest c hc A (q+1)) hu).trans
      (congrArg Subtype.val (testTerm_d c hc A U q u))
  · exact (congrArg (globalTest c hc A (q+1)) hv).trans
      (congrArg Subtype.val (testTerm_d c hc A V q v))

theorem test_boundary (h : U ⊔ V = ⊤) (q : ℕ) (x : testH c hc A (U ⊔ V) q) :
    formsBoundary c hc A h q (extendForms c hc A (U ⊔ V) q (fromTests c hc A _ q x)) =
      fromTests c hc A (U ⊓ V) (q+1) (testBoundary c hc A U V q x) := by
  obtain ⟨a,rfl⟩ := testClass_surjective c hc A (U ⊔ V) q x
  exact test_boundary_class c hc A h q a

end Relative

end ANNS.ChapterII.LocalDeRham

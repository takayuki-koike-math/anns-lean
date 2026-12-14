module

public import ANNS.ChapterI.CompactCurrentRepresentative

/-! # I.8.53. Evaluation on the continuous dual with Hausdorff next cohomology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection FlatBundleCurrents CategoryTheory

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance instCompactCurrentEvaluation1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instCompactCurrentEvaluation2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instCompactCurrentEvaluation3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instCompactCurrentEvaluation4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance instCompactCurrentEvaluation5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance instCompactCurrentEvaluation6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

local instance instCompactCurrentEvaluation7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

theorem nativeCompactClass_continuous_eval (p : ℕ) (T : StrongDual ℂ (Forms A p))
    (hT : c.KillsExactTests hc A p T)
    [T2Space (c.nativeDeRham hc A (p+1))]
    (α : NonnegativeCohomology.cycles (c.nativeDualD hc A) p) :
    c.nativeCompactDuality hc A p (c.nativeCompactClass hc A p T hT)
      (c.nativeDualClassOf hc A p α) = T α.val := by
  cases p with
  | zero =>
    let e := c.nativeCompactDegreeEquiv hc A ((Module.finrank ℝ E : ℕ) - (0:ℤ))
      (Module.finrank ℝ E) (sub_zero _)
    let f := compactZeroComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E)
    let z := f.symm (Submodule.Quotient.mk T)
    change compactZeroDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) (e (e.symm z)) (c.nativeDualClassOf hc A 0 α) = T α.val
    rw [e.apply_symm_apply,compactZeroDuality,LinearEquiv.trans_apply]
    have he : f z = Submodule.Quotient.mk T := f.apply_symm_apply _
    rw [show compactZeroComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) z = _ from he]
    rfl
  | succ k =>
    let e := compactPositiveComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) k 0
    let z : CompactCurrentCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) k 0 := Submodule.Quotient.mk (c.signedFunctional hc A k T hT)
    change compactCurrentDualityEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) k 0 (e (e.symm z)) (c.nativeDualClassOf hc A (k+1) α) = T α.val
    rw [e.apply_symm_apply]
    rfl

end ANNS.CousinData.Cocycle

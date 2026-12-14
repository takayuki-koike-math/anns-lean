module

public import ANNS.ChapterI.NativeDualComplex

/-! # I.8.53. Evaluation of actual compact current representatives, including degree zero -/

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

local instance nativeCCRep1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCCRep2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCCRep3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCCRep4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeCCRep5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeCCRep6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

local instance nativeCCRep7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

/-- The compact current is a cocycle precisely when it kills boundaries of tests.
At test degree zero the condition is vacuous. -/
def KillsExactTests : (p : ℕ) → StrongDual ℂ (Forms A p) → Prop
  | 0, _ => True
  | k+1, T => ∀ α : Forms A k, T (c.nativeDualD hc A k α) = 0

def signedFunctional (k : ℕ) (T : StrongDual ℂ (Forms A (k+1)))
    (hT : c.KillsExactTests hc A (k+1) T) :
    CompactCurrentCycles A (c.nativeConnection hc A) k 0 := by
  refine ⟨T,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change (-1:ℂ)^(0+2) * T (c.nativeDualD hc A k f) = 0
  rw [show T (c.nativeDualD hc A k f) = 0 from hT f, mul_zero]

/-- The actual signed integer-graded current class of a closed functional. -/
def nativeCompactClass : (p : ℕ) → (T : StrongDual ℂ (Forms A p)) →
    c.KillsExactTests hc A p T →
      c.nativeCompactCohomology hc A ((Module.finrank ℝ E : ℕ) - (p:ℤ))
  | 0, T, _ =>
    (c.nativeCompactDegreeEquiv hc A _ _ (sub_zero _)).symm
      ((compactZeroComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
        (Module.finrank ℝ E)).symm (Submodule.Quotient.mk T))
  | k+1, T, hT =>
    (compactPositiveComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) k 0).symm
        (Submodule.Quotient.mk (c.signedFunctional hc A k T hT))

theorem nativeCompactClass_evaluation (p : ℕ) (T : StrongDual ℂ (Forms A p))
    (hT : c.KillsExactTests hc A p T)
    [FiniteDimensional ℂ (c.nativeDeRham hc A p)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (p+1))]
    (α : NonnegativeCohomology.cycles (c.nativeDualD hc A) p) :
    c.nativeCompactFiniteDuality hc A p (c.nativeCompactClass hc A p T hT)
      (c.nativeDualClassOf hc A p α) = T α.val := by
  cases p with
  | zero =>
    let e := c.nativeCompactDegreeEquiv hc A ((Module.finrank ℝ E : ℕ) - (0:ℤ))
      (Module.finrank ℝ E) (sub_zero _)
    let f := compactZeroComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E)
    let z := f.symm (Submodule.Quotient.mk T)
    change compactFiniteZeroDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) (e (e.symm z)) (c.nativeDualClassOf hc A 0 α) = T α.val
    rw [e.apply_symm_apply,compactFiniteZeroDuality,LinearEquiv.trans_apply]
    have he : f z = Submodule.Quotient.mk T := f.apply_symm_apply _
    rw [show compactZeroComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) z = _ from he]
    rfl
  | succ k =>
    let e := compactPositiveComparison A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) k 0
    let z : CompactCurrentCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) k 0 := Submodule.Quotient.mk (c.signedFunctional hc A k T hT)
    change finiteCurrentAlgebraicDualEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) k 0 (e (e.symm z)) (c.nativeDualClassOf hc A (k+1) α) = T α.val
    rw [e.apply_symm_apply]
    rfl

end ANNS.CousinData.Cocycle

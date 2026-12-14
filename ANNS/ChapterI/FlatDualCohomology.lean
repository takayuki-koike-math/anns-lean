module

public import ANNS.ChapterI.FlatDualDifferential
public import ANNS.ChapterI.NonnegativeCohomologyEquiv
public import ANNS.ChapterI.NativeDualComplex

/-! # Original topological dual-coefficient cohomology and the dual cocycle quotient

Degree zero is the original kernel; positive degrees are the original
topological kernel/image quotients. The equivalence preserves actual cycle
representatives and uses the actual two differentials.
-/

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
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance flatDualCohomology1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualCohomology2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualCohomology3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualCohomology4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance flatDualCohomology5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance flatDualCohomology6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance flatDualCohomology7 : ∀ p,AddCommGroup (Primal.Forms (c.dualAdaptedCenters hc A) p) := fun _ ↦ inferInstance
local instance flatDualCohomology8 : ∀ p,Module ℂ (Primal.Forms (c.dualAdaptedCenters hc A) p) := fun _ ↦ inferInstance

def nativeDualPrimalCohomologyEquiv (p : ℕ) : c.nativeDeRham hc A p ≃ₗ[ℂ]
    FlatPrimalDeRham.Cohomology (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
      (c.dualAdaptedCenters hc A) p :=
  (c.nativeDualCohomologyEquiv hc A p).symm.trans
    (NonnegativeCohomology.cohomologyEquiv (c.nativeDualD hc A) (c.nativeDualD_square hc A)
      (FlatPrimalDeRham.d (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))
      (FlatPrimalDeRham.d_square (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))
      (c.dualPrimalFormsEquiv hc A) (c.toDualPrimalForms_d hc A) p)

def nativeDualCycleToPrimal (p : ℕ) (α : NonnegativeCohomology.cycles (c.nativeDualD hc A) p) :
    FlatPrimalDeRham.cycles (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
      (c.dualAdaptedCenters hc A) p :=
  ⟨c.toDualPrimalForms hc A α.val,by
    have h := c.toDualPrimalForms_d hc A p α.val
    change c.dualPrimalFormsEquiv hc A (p+1) (c.nativeDualD hc A p α.val)=_ at h
    rw [α.property,map_zero] at h
    exact h.symm⟩

theorem nativeDualPrimalCohomologyEquiv_classOf (p : ℕ)
    (α : NonnegativeCohomology.cycles (c.nativeDualD hc A) p) :
    c.nativeDualPrimalCohomologyEquiv hc A p (c.nativeDualClassOf hc A p α)=
      FlatPrimalDeRham.classOf (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
        (c.dualAdaptedCenters hc A) p (c.nativeDualCycleToPrimal hc A p α) := by
  change NonnegativeCohomology.cohomologyEquiv _ _ _ _ _ _ p
    ((c.nativeDualCohomologyEquiv hc A p).symm ((c.nativeDualCohomologyEquiv hc A p)
      (NonnegativeCohomology.classOf (c.nativeDualD hc A) (c.nativeDualD_square hc A) p α)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

end ANNS.CousinData.Cocycle

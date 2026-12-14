module

public import ANNS.ChapterI.NativeDualComplex
public import ANNS.ChapterI.NonnegativeCohomologyTopology

/-! # The uniform native dual complex has the original quotient topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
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

local instance nativeDualTopologyModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualTopologyModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualTopologyModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualTopologyFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualTopologySmoothGroup : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualTopologySmoothModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualTopologySmoothTopology : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

instance nativeDeRhamTopologicalAddGroup (p : ℕ) : IsTopologicalAddGroup (c.nativeDeRham hc A p) := by
  cases p <;> exact inferInstance

instance nativeDeRhamContinuousSMul (p : ℕ) : ContinuousSMul ℂ (c.nativeDeRham hc A p) := by
  cases p <;> exact inferInstance

def nativeDualCohomologyContinuousEquiv : (p : ℕ) →
    c.nativeDualCohomology hc A p ≃L[ℂ] c.nativeDeRham hc A p
  | 0 => NonnegativeCohomology.zeroContinuousEquiv (c.nativeDualD hc A) (c.nativeDualD_square hc A)
  | _+1 => ContinuousLinearEquiv.refl ℂ _

theorem nativeDualCohomologyContinuousEquiv_apply (p : ℕ) (x : c.nativeDualCohomology hc A p) :
    c.nativeDualCohomologyContinuousEquiv hc A p x=c.nativeDualCohomologyEquiv hc A p x := by
  cases p <;> rfl

end ANNS.CousinData.Cocycle

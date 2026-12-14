module

public import ANNS.ChapterI.FlatCocycleCurrentDuality
public import ANNS.ChapterI.NonnegativeCohomologyEquiv
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # The original dual-coefficient complex in uniform nonnegative degrees

Degree zero is the original kernel; positive degrees are the original
topological kernel/image quotients. The equivalence preserves actual cycle
representatives and uses the original connection differential.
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

local instance nativeDualComplex1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualComplex2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualComplex3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualComplex4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualComplex5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualComplex6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

def nativeDualD (p : ℕ) : Forms A p →ₗ[ℂ] Forms A (p+1) :=
  (smoothDCLM (p := p) A (c.nativeConnection hc A)).toLinearMap

theorem nativeDualD_square (p : ℕ) (η : Forms A p) :
    c.nativeDualD hc A (p+1) (c.nativeDualD hc A p η)=0 :=
  smoothD_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) η

abbrev nativeDualCohomology (p : ℕ) :=
  NonnegativeCohomology.Cohomology (c.nativeDualD hc A) (c.nativeDualD_square hc A) p

def nativeDualCohomologyEquiv : (p : ℕ) → c.nativeDualCohomology hc A p ≃ₗ[ℂ] c.nativeDeRham hc A p
  | 0 => NonnegativeCohomology.zeroEquiv (c.nativeDualD hc A) (c.nativeDualD_square hc A)
  | _+1 => LinearEquiv.refl ℂ _

def nativeDualClassOf (p : ℕ) : NonnegativeCohomology.cycles (c.nativeDualD hc A) p →ₗ[ℂ]
    c.nativeDeRham hc A p :=
  (c.nativeDualCohomologyEquiv hc A p).toLinearMap.comp
    (NonnegativeCohomology.classOf (c.nativeDualD hc A) (c.nativeDualD_square hc A) p)

end ANNS.CousinData.Cocycle

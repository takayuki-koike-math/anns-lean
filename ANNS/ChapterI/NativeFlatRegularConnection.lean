module

public import ANNS.ChapterI.NativeOpenRegularConnection
public import ANNS.ChapterI.NativeOpenCurrentConnecting
public import ANNS.ChapterI.NativeOpenFlatConnecting

/-! # Integration and the actual flat connection for a nontrivial bundle

The connection and its dual are constructed from the locally constant
Cousin cocycle. No flat differential or integration identity is supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFlatIntegration
open BundleConnection Primal

variable {ι M G : Type*} {p q : ℕ} [TopologicalSpace M]
    [ChartedSpace (ExteriorFormalAdjoint.Space p q) M]
    [IsManifold 𝓘(ℝ,ExteriorFormalAdjoint.Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := ExteriorFormalAdjoint.Space p q)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := ExteriorFormalAdjoint.Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := ExteriorFormalAdjoint.Space p q)
      (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

def integration {i j : ℕ} (b : Module.Basis (Fin i ⊕ Fin j) ℝ (ExteriorFormalAdjoint.Space p q))
    (U : Opens M) : Primal.Open.Space A U i →ₗ[ℂ] NativeOpenCurrents.Current A U j :=
  NativeRegularCurrent.openCurrentLM A b volume O K U

theorem integration_restriction {i j : ℕ}
    (b : Module.Basis (Fin i ⊕ Fin j) ℝ (ExteriorFormalAdjoint.Space p q))
    (U V : Opens M) (h : U ≤ V) (α : Primal.Open.Space A V i) :
    integration c hc A O K b U (Primal.Open.restriction A U V h α)=
      NativeOpenCurrents.restriction A U V h j (integration c hc A O K b V α) :=
  NativeRegularCurrent.openCurrent_restriction A b volume O K U V h α

theorem integration_pairRestriction {i j : ℕ}
    (b : Module.Basis (Fin i ⊕ Fin j) ℝ (ExteriorFormalAdjoint.Space p q))
    (U V : Opens M) (α : Primal.Open.Space A (U ⊔ V) i) :
    NativeOpenCurrents.pairRestriction A U V j (integration c hc A O K b (U ⊔ V) α)=
      (integration c hc A O K b U (Primal.Open.diagonal A U V i α).1,
       integration c hc A O K b V (Primal.Open.diagonal A U V i α).2) :=
  Prod.ext (integration_restriction c hc A O K b U (U ⊔ V) le_sup_left α).symm
    (integration_restriction c hc A O K b V (U ⊔ V) le_sup_right α).symm

theorem integration_difference {i j : ℕ}
    (b : Module.Basis (Fin i ⊕ Fin j) ℝ (ExteriorFormalAdjoint.Space p q))
    (U V : Opens M) (α : Primal.Open.Space A U i × Primal.Open.Space A V i) :
    NativeOpenCurrents.difference A U V j
      (integration c hc A O K b U α.1,integration c hc A O K b V α.2)=
        integration c hc A O K b (U ⊓ V) (Primal.Open.difference A U V i α) :=
  (NativeRegularCurrent.openCurrent_difference A b volume O K U V α).symm

theorem integration_d (U : Opens M) (α : Primal.Open.Space A U p) :
    (-1 : ℂ)^(p+1) • NativeOpenCurrents.d A (c.nativeConnection hc A) U q
        (integration c hc A O K (rightBasis p q) U α)=
      integration c hc A O K (leftBasis p q) U (NativeOpenFlat.d c hc A U p α) := by
  have H := NativeRegularCurrent.openCurrent_d A (c.nativePrimalConnection hc A) O U K α
  rw [c.nativePrimalConnection_dual hc A] at H
  exact H

theorem integration_unsigned_d (U : Opens M) (α : Primal.Open.Space A U p) :
    NativeOpenCurrents.d A (c.nativeConnection hc A) U q
        (integration c hc A O K (rightBasis p q) U α)=
      (-1 : ℂ)^(p+1) • integration c hc A O K (leftBasis p q) U (NativeOpenFlat.d c hc A U p α) := by
  have hs : (-1 : ℂ)^(p+1)*(-1 : ℂ)^(p+1)=1 := by rw [← mul_pow]; simp
  have H := congrArg (fun T ↦ (-1 : ℂ)^(p+1) • T) (integration_d c hc A O K U α)
  simpa only [smul_smul,hs,one_smul] using H

def closedIntegration (U : Opens M) (α : NativeOpenFlat.cycles c hc A U p) :
    NativeOpenCurrents.cycles A (c.nativeConnection hc A) U (q+1) :=
  ⟨integration c hc A O K (rightBasis p q) U α.val,by
    change NativeOpenCurrents.d A (c.nativeConnection hc A) U q _=0
    rw [integration_unsigned_d,show NativeOpenFlat.d c hc A U p α.val=0 from α.property,map_zero]
    apply ContinuousLinearMap.ext
    intro f
    change (-1 : ℂ)^(p+1)*0=0
    exact mul_zero _⟩

end ANNS.NativeFlatIntegration

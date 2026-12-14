module

public import ANNS.ChapterI.NativeFlatRegularConnection
public import ANNS.ChapterI.NativeOpenGeometricCurrents

/-! # I.8.53: one ordered integration family in a fixed manifold dimension

All complementary degrees use the same ordered coordinate basis. The two
adjacent bases in the proved intrinsic adjoint formula agree with this
family. Thus the signed connection formula is a single dimension-indexed
statement, rather than a collection of unrelated choices of bases.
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

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

def orderedBasis (n p q : ℕ) (h : p+q=n) : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).reindex (finSumFinEquiv.trans (finCongr h)).symm

theorem orderedBasis_left (p q : ℕ) :
    orderedBasis (p+q+1) (p+1) q (by omega)=leftBasis p q := rfl

theorem orderedBasis_right (p q : ℕ) :
    orderedBasis (p+q+1) p (q+1) (by omega)=rightBasis p q := rfl

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

def integration (U : Opens M) (p q : ℕ) (h : p+q=n) :
    Primal.Open.Space A U p →ₗ[ℂ] NativeOpenCurrents.Current A U q :=
  NativeRegularCurrent.openCurrentLM A (orderedBasis n p q h) volume O K U

theorem integration_restriction (U V : Opens M) (hUV : U ≤ V) (p q : ℕ) (h : p+q=n)
    (α : Primal.Open.Space A V p) :
    integration c hc A O K U p q h (Primal.Open.restriction A U V hUV α)=
      NativeOpenCurrents.restriction A U V hUV q (integration c hc A O K V p q h α) :=
  NativeRegularCurrent.openCurrent_restriction A (orderedBasis n p q h) volume O K U V hUV α

theorem integration_d (U : Opens M) (p q : ℕ) (h : n=p+q+1) (α : Primal.Open.Space A U p) :
    CurrentSigns.sign n q • NativeOpenCurrents.d A (c.nativeConnection hc A) U q
      (integration c hc A O K U p (q+1) (by omega) α)=
        integration c hc A O K U (p+1) q (by omega) (NativeOpenFlat.d c hc A U p α) := by
  subst n
  rw [CurrentSigns.sign_of_degree (p+q+1) q p (by omega)]
  exact NativeFlatIntegration.integration_d c hc A O K U α

theorem integration_unsigned_d (U : Opens M) (p q : ℕ) (h : n=p+q+1) (α : Primal.Open.Space A U p) :
    NativeOpenCurrents.d A (c.nativeConnection hc A) U q
      (integration c hc A O K U p (q+1) (by omega) α)=
        (-1 : ℂ)^(p+1) • integration c hc A O K U (p+1) q (by omega) (NativeOpenFlat.d c hc A U p α) := by
  subst n
  exact NativeFlatIntegration.integration_unsigned_d c hc A O K U α

end ANNS.NativeFixedIntegration

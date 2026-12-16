module

public import ANNS.ChapterII.OpenMVSigned
public import ANNS.ChapterI.NativeIntegrationConnectingDiagram
public import ANNS.ChapterI.NativeIntegrationMayerVietorisDiagram

/-! # ANNS II.3.65–67. The three maps between signed-current quotients are the sheaf maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}

open NativeOpenSignedCurrents

theorem signed_diagonal (e : U ⊔ V = ⊤) (p q : ℕ) (hp : p+q=n)
    (x : (H M p).obj (flatSheaf c hc A)) :
    restrictionOnQuotients A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q
      (signedWhole c hc A O K (U ⊔ V) e p q hp x) =
    (signed c hc A O K U p q hp (globalRes U p x),signed c hc A O K V p q hp (globalRes V p x)) := by
  rw [signedWhole_apply,signed_apply,signed_apply]
  have he := DFunLike.congr_fun (cohomologyMap_diagonal c hc A O K U V p q hp)
    (whole c hc A (U ⊔ V) e p x)
  rw [LinearMap.comp_apply,forms_diagonal] at he
  exact he.symm

theorem signed_difference (U V : Opens M) (p q : ℕ) (hp : p+q=n)
    (x : SheafH c hc A U p) (y : SheafH c hc A V p) :
    differenceOnQuotients A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q
      (signed c hc A O K U p q hp x,signed c hc A O K V p q hp y) =
    signed c hc A O K (U ⊓ V) p q hp (localRes inf_le_left p x - localRes inf_le_right p y) := by
  rw [signed_apply,signed_apply,signed_apply]
  have he := DFunLike.congr_fun (cohomologyMap_difference c hc A O K U V p q hp)
    (localForms c hc A U p x,localForms c hc A V p y)
  rw [LinearMap.comp_apply,forms_difference] at he
  exact he.symm

theorem signed_connecting (e : U ⊔ V = ⊤) (p q : ℕ) (hp : n=p+q+1)
    (x : SheafH c hc A (U ⊓ V) p) :
    signedWhole c hc A O K (U ⊔ V) e (p+1) q (by omega) (localConnecting e p x) =
    connectingOnQuotients A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U V q
      (signed c hc A O K (U ⊓ V) p (q+1) (by omega) x) := by
  rw [signedWhole_apply,forms_connecting,signed_apply]
  exact DFunLike.congr_fun (cohomologyMap_connecting c hc A O K U V p q hp)
    (localForms c hc A (U ⊓ V) p x)

end ANNS.ChapterII.LocalDeRham.OpenFlat

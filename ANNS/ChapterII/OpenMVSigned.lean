module

public import ANNS.ChapterII.OpenMVCurrents
public import ANNS.ChapterII.OpenMVFormBoundary
public import ANNS.ChapterI.NativeIntegrationNaturality

/-! # ANNS II.3.65–67. Local comparison with signed currents dual to tests in complementary degree. -/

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

include O K in
def signed (W : Opens M) (p q : ℕ) (hp : p+q=n) :
    SheafH c hc A W p ≃ₗ[ℂ] NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W q :=
  (localCurrent c hc A O K W p).trans (nonnegativeCurrentEquiv c hc A W p q hp)

theorem signed_apply (W : Opens M) (p q : ℕ) (hp : p+q=n) (x : SheafH c hc A W p) :
    signed c hc A O K W p q hp x =
      cohomologyMap c hc A O K W p q hp (localForms c hc A W p x) := by
  rw [signed,LinearEquiv.trans_apply,localCurrent_induced]
  exact nonnegativeCurrentEquiv_map c hc A O K W p q hp _

theorem signed_restrict (i : V ≤ U) (p q : ℕ) (hp : p+q=n) (x : SheafH c hc A U p) :
    signed c hc A O K V p q hp (localRes i p x) =
      NativeOpenCurrents.cohomologyRestriction A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) V U i q (signed c hc A O K U p q hp x) := by
  rw [signed_apply,forms_restrict,cohomologyMap_restriction,signed_apply]

include O K in
def signedWhole (W : Opens M) (e : W = ⊤) (p q : ℕ) (hp : p+q=n) :
    (H M p).obj (flatSheaf c hc A) ≃ₗ[ℂ] NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W q :=
  (whole c hc A W e p).trans ((localForms c hc A W p).symm.trans (signed c hc A O K W p q hp))

theorem signedWhole_apply (W : Opens M) (e : W = ⊤) (p q : ℕ) (hp : p+q=n)
    (x : (H M p).obj (flatSheaf c hc A)) :
    signedWhole c hc A O K W e p q hp x =
      cohomologyMap c hc A O K W p q hp (whole c hc A W e p x) := by
  rw [signedWhole,LinearEquiv.trans_apply,LinearEquiv.trans_apply,signed_apply,
    LinearEquiv.apply_symm_apply]

theorem signedWhole_global (W : Opens M) (e : W = ⊤) (p q : ℕ) (hp : p+q=n)
    (x : (H M p).obj (flatSheaf c hc A)) :
    signedWhole c hc A O K W e p q hp x =
      signed c hc A O K W p q hp (globalRes W p x) := by
  rw [signedWhole_apply,whole_apply,signed_apply,forms_global]

end ANNS.ChapterII.LocalDeRham.OpenFlat

module

public import ANNS.ChapterII.LocalDRCompactBaseDual
public import ANNS.ChapterII.LocalDRForgetGeometric
public import ANNS.ChapterI.NativeCompactIntegration

/-! # ANNS II.3.65, II.3.73. Compatibility with the original signed integration map on a compact base. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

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

variable [CompactSpace M]

theorem forgetCurrents_compact (q p : ℕ) (h : q+p=n) (x : CompactGeometric c hc A q) :
    forgetCurrents c hc A K q x =
      FlatBundleCurrents.compactBaseGeometricEquiv A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K n p q (by omega) x := by
  rw [forgetCurrents_eq_map]
  exact DualComplex.forgetMap_compact A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n K (by simp) p q (by omega) x

private theorem compareDual {P Q R S : Type} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup S] [Module ℂ S] (a : P ≃ₗ[ℂ] Q) (b : Q ≃ₗ[ℂ] R)
    (d : S ≃ₗ[ℂ] R) (x : R) :
    (a.trans (b.trans d.symm)) (a.symm (b.symm x)) = d.symm x := by
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem forget_compactGeometricCohomologyMap (q p : ℕ) (h : q+p=n)
    (x : FlatPrimalDeRham.Cohomology c hc A q) :
    forgetCurrents c hc A K q (compactGeometricCohomologyMap c hc A O K q p h x) =
      globalGeometricCohomologyMap c hc A O K q p h x := by
  rw [forgetCurrents_compact c hc A K q p h]
  let : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
    fun _ ↦ inferInstance
  let : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
    fun _ ↦ inferInstance
  let : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
    fun _ ↦ inferInstance
  let : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
    fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
  let : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
    fun _ ↦ inferInstance
  let : ∀ p, AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
  let : ∀ p, Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
  let : ∀ p, TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
  let : ∀ p, ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
  exact compareDual
    (ContinuousDualComplex.integerUnsignedEquivAt
      (fun p ↦ BundleConnection.smoothDCLM (p := p) A (c.nativeConnection hc A))
      (BundleConnection.smoothDCLM_square_parallel A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A)) n p q (by omega))
    (FlatBundleCurrents.compactBaseCohomologyEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K p)
    (ContinuousDualComplex.integerUnsignedEquivAt
      (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
      (FlatBundleCurrents.testDifferential_square A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K) n p q (by omega))
    (globalCohomologyMap c hc A O K q p h x)

/-- On a compact base the compact-support comparison recovers Chapter I
after identifying all smooth forms with compactly supported forms. -/
theorem formula73_compact (q p : ℕ) (h : q+p=n) (x : CompactDeRham c hc A q) :
    formula73 c hc A O K q x =
      compactGeometricCohomologyMap c hc A O K q p h (forgetForms c hc A q x) := by
  apply (FlatBundleCurrents.compactBaseGeometricEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K n p q (by omega)).injective
  rw [← forgetCurrents_compact c hc A K q p h,← forgetCurrents_compact c hc A K q p h,
    forget_integration_apply c hc A O K q p h,forget_compactGeometricCohomologyMap]

end ANNS.ChapterII.LocalDeRham

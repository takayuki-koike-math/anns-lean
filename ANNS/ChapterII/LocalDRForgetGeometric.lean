module

public import ANNS.ChapterII.LocalDRTestFactor
public import ANNS.ChapterII.LocalDRForgetCurrents

/-! # ANNS II.3.65, II.3.73. The derived support map on currents is literal restriction to LF tests. -/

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

abbrev forgetGeometricMap :=
  DualComplex.forgetMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n K

theorem forgetCurrents_below (p q : ℕ) (h : q+p=n)
    (z : NonnegativeCohomology.cycles (IntegerCochain.d (fullComplex c hc A)) q) :
    forgetCurrents c hc A K q (IntegerCochain.homologyClass _ q z) =
      (HomologicalComplex.homologyMap (forgetGeometricMap c hc A K) q).hom
        (IntegerCochain.homologyClass _ q z) := by
  have ht : Subsingleton ((fullComplex c hc A).X (-1)) :=
    DualComplex.below A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n (by simp)
  have he : currentComparison c hc A K q = topCurrents c hc A K q p h := by
    have hp : p=n-q := by omega
    subst p
    unfold currentComparison
    rw [dite_eq_left (show q ≤ n by omega)]
  let Γ := c.nativeConnection hc A
  let hΓ := c.nativeConnection_parallel hc A
  let y := NonnegativeCohomology.cyclesMap (IntegerCochain.d (fullComplex c hc A))
    (currents c hc A).δc (fun i ↦ (restrictionEquiv c hc A i).toLinearMap)
    (restrictionEquiv_d c hc A) q z
  let w : NonnegativeCohomology.cycles (currents c hc A).δ q :=
    ⟨y.val.val,congrArg Subtype.val y.property⟩
  have htop := DualComplex.unsigned_open A Γ hΓ n (by simp) p q (by omega) z w rfl
  change currentComparison c hc A K q
    ((currents c hc A).forget q (compactCurrentComparison c hc A q
      (IntegerCochain.homologyClass _ q z))) = _
  rw [he,compactCurrentComparison,LinearEquiv.trans_apply,IntegerCochain.homologyEquiv_homologyClass]
  change topCurrents c hc A K q p h (NonnegativeCohomology.classOf _ (currents c hc A).sq q w) = _
  rw [topCurrents,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq]
  exact (congrArg (NativeOpenCurrents.topCohomologyEquiv A Γ hΓ K p) htop).trans
    ((DualComplex.top_onOpen A Γ hΓ K p _).trans
      (DualComplex.unsigned_forget A Γ hΓ n K p q (by omega) z).symm)

theorem forgetCurrents_eq_map (q : ℕ) (x : CompactGeometric c hc A q) :
    forgetCurrents c hc A K q x =
      (HomologicalComplex.homologyMap (forgetGeometricMap c hc A K) q).hom x := by
  by_cases hq : q ≤ n
  · have ht : Subsingleton ((fullComplex c hc A).X (-1)) :=
      DualComplex.below A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n (by simp)
    obtain ⟨z,rfl⟩ := IntegerCochain.homologyClass_surjective (fullComplex c hc A) q x
    exact forgetCurrents_below c hc A K (n-q) q (by omega) z
  · exact (FlatBundleCurrents.geometric_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K n q (by omega)).elim _ _

end ANNS.ChapterII.LocalDeRham

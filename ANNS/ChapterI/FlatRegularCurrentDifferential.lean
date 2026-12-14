module

public import ANNS.ChapterI.FlatRegularCurrents
public import ANNS.ChapterI.FlatPrimalCohomology

/-! # Native regular-current differentiation and positive-degree primitives

The comparison uses the actual signed transpose on native LF test forms.
On a contractible full chart a closed positive-degree primal form integrates
to the boundary of the regular current of a proved smooth primitive.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction ExteriorFormalAdjoint

variable {ι M G : Type*} {p q r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space p q) M] [IsManifold 𝓘(ℝ,Space p q) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Space p q))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Space p q) ∞ M)
    (hs : a.source=univ) (K : CompactExhaustion M)

theorem flatRegularCurrent_d (α : BundleConnection.Primal.Forms A p) :
    BundleConnection.currentD (p := q) A (c.nativeConnection hc A) K p
      (c.flatRegularCurrent hc A a ha hs K (BundleConnection.rightBasis p q) α)=
        c.flatRegularCurrent hc A a ha hs K (BundleConnection.leftBasis p q)
          (BundleConnection.Primal.smoothD A (c.nativePrimalConnection hc A) α) := by
  apply ContinuousLinearMap.ext
  intro β
  rw [BundleConnection.currentD_apply]
  change (-1 : ℂ)^(p+1)*OpenEuclideanForms.regularCurrent volume (targetOpen a)
    (BundleConnection.rightBasis p q) (c.flatPrimalToOpen hc A a ha α)
      (c.flatTestContinuousEquiv hc A a ha hs K (BundleConnection.testDCLM A (c.nativeConnection hc A) K β))=
    OpenEuclideanForms.regularCurrent volume (targetOpen a) (BundleConnection.leftBasis p q)
      (c.flatPrimalToOpen hc A a ha (BundleConnection.Primal.smoothD A (c.nativePrimalConnection hc A) α))
        (c.flatTestContinuousEquiv hc A a ha hs K β)
  rw [c.flatTestContinuousEquiv_d,c.flatPrimalToOpen_d]
  exact congrArg (fun T ↦ T (c.flatTestContinuousEquiv hc A a ha hs K β))
    (OpenEuclideanForms.regularCurrent_d (targetOpen a) (c.flatPrimalToOpen hc A a ha α))

variable [hcontract : ContractibleSpace (targetOpen a)]

include hcontract in
theorem flatRegularCurrent_positive_primitive (η : BundleConnection.Primal.Forms A (p+1))
    (hη : FlatPrimalDeRham.d c hc A (p+1) η=0) :
    ∃ S : FlatBundleCurrents.Current A K (q+1),
      BundleConnection.currentD (p := q) A (c.nativeConnection hc A) K p S=
        c.flatRegularCurrent hc A a ha hs K (BundleConnection.leftBasis p q) η := by
  obtain ⟨β,hβ⟩ := c.flatPrimal_contractible_primitive hc A a ha hs η hη
  refine ⟨c.flatRegularCurrent hc A a ha hs K (BundleConnection.rightBasis p q) β,?_⟩
  rw [c.flatRegularCurrent_d]
  exact congrArg (c.flatRegularCurrent hc A a ha hs K (BundleConnection.leftBasis p q)) hβ

end ANNS.CousinData.Cocycle

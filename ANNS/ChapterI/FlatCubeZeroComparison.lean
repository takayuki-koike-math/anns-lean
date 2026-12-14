module

public import ANNS.ChapterI.FlatPrimalConstants
public import ANNS.ChapterI.FlatCubeIntegration
public import ANNS.ChapterI.DiffeomorphicCubeDeRham

/-! # I.8.52: the nonzero flat-coefficient comparison is actual integration

The ordinary and current quotients have their expected coefficients. In
degree zero the comparison sends every closed native primal form to the
intrinsic integral of its actual pairing with the dual-valued test form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction FlatBundleCurrents

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (ht : targetOpen a=CompactCube.standardDomain n) (K : CompactExhaustion M)

def flatCubeOrdinaryZeroEquiv : FlatPrimalDeRham.Cohomology c hc A 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  c.flatPrimalZeroEquiv hc A a ha hs
    (by change IsPreconnected (targetOpen a : Set (Fin n → ℝ)); rw [ht]; exact (CompactCube.standardDomain_convex n).isPreconnected)
    (fun _ ↦ 1/2) (by change (fun _ ↦ 1/2) ∈ targetOpen a; rw [ht]; intro i; constructor <;> norm_num)

include a ha hs ht in
omit [T2Space M] in
theorem flatCubeOrdinary_positive (p : ℕ) : Subsingleton (FlatPrimalDeRham.Cohomology c hc A (p+1)) := by
  let : ContractibleSpace (targetOpen a) := by rw [ht]; exact CompactCube.standardDomain_contractible n
  exact c.flatPrimal_contractible_positive hc A a ha hs p

def flatCubeZeroIntegrationEquiv : FlatPrimalDeRham.Cohomology c hc A 0 ≃ₗ[ℂ]
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n :=
  (c.flatCubeOrdinaryZeroEquiv hc A a ha hs ht).trans (c.flatCubeTopEquiv hc A a ha hs ht K).symm

theorem flatCubeZeroIntegrationEquiv_classOf (η : FlatPrimalDeRham.cycles c hc A 0) :
    c.flatCubeZeroIntegrationEquiv hc A a ha hs ht K (FlatPrimalDeRham.classOf c hc A 0 η)=
      c.flatCubeIntegralClass hc A a ha hs ht K
        (c.flatCubeOrdinaryZeroEquiv hc A a ha hs ht (FlatPrimalDeRham.classOf c hc A 0 η)) := by
  apply (c.flatCubeTopEquiv hc A a ha hs ht K).injective
  rw [c.flatCubeTopEquiv_integral]
  exact (c.flatCubeTopEquiv hc A a ha hs ht K).apply_symm_apply _

theorem flatCubeZeroIntegrationEquiv_constant (v : Fin r → ℂ) :
    c.flatCubeZeroIntegrationEquiv hc A a ha hs ht K
      (FlatPrimalDeRham.classOf c hc A 0 (c.flatPrimalConstantCycle hc A a ha hs v))=
        c.flatCubeIntegralClass hc A a ha hs ht K v := by
  rw [c.flatCubeZeroIntegrationEquiv_classOf]
  unfold flatCubeOrdinaryZeroEquiv
  rw [c.flatPrimalZeroEquiv_constant]

variable [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def flatClosedZeroPairTest (η : FlatPrimalDeRham.cycles c hc A 0) (f : Tests A K n) :
    ManifoldCompactDeRham.Space D K n :=
  c.flatPairTest hc A D K
    (c.flatCubeOrdinaryZeroEquiv hc A a ha hs ht (FlatPrimalDeRham.classOf c hc A 0 η)) f

omit [SigmaCompactSpace M] [T2Space M] in
theorem flatClosedZeroPairTest_apply (η : FlatPrimalDeRham.cycles c hc A 0) (f : Tests A K n)
    (x : M) (w : Fin n → TangentSpace 𝓘(ℝ,Fin n → ℝ) x) :
    ManifoldSimplexCurrents.scalarForm D (c.flatClosedZeroPairTest hc A a ha hs ht K D η f).val x w=
      ((A.formCover (Fin n)).glue f.val) x w (η.val.val x (fun i : Fin 0 ↦ i.elim0)) := by
  change ManifoldSimplexCurrents.scalarForm D (c.flatPairForm hc A D
    (c.flatCubeOrdinaryZeroEquiv hc A a ha hs ht (FlatPrimalDeRham.classOf c hc A 0 η)) f.val) x w=_
  rw [c.flatPairForm_scalar,c.flatPairSection_apply]
  have he := c.flatPrimal_closed_zero_constant hc A a ha hs
    (by change IsPreconnected (targetOpen a : Set (Fin n → ℝ)); rw [ht]; exact (CompactCube.standardDomain_convex n).isPreconnected)
    (fun _ ↦ 1/2) (by change (fun _ ↦ 1/2) ∈ targetOpen a; rw [ht]; intro i; constructor <;> norm_num) η
  have hv := congrArg (fun z : FlatPrimalDeRham.cycles c hc A 0 ↦ z.val.val x (fun i : Fin 0 ↦ i.elim0)) he
  rw [show (c.flatPrimalConstantCycle hc A a ha hs _).val.val x (fun i : Fin 0 ↦ i.elim0)=_ from
    c.flatPrimalConstant_apply hc A a ha hs _ x _] at hv
  exact congrArg (((A.formCover (Fin n)).glue f.val) x w) hv

theorem flatCubeZeroIntegration_intrinsic (η : FlatPrimalDeRham.cycles c hc A 0) (f : Tests A K n) :
    c.flatCubeIntegralCurrent hc A a ha hs ht K
      (c.flatCubeOrdinaryZeroEquiv hc A a ha hs ht (FlatPrimalDeRham.classOf c hc A 0 η)) f=
        FullChart.integrationCurrent a D ha hs (Pi.basisFun ℝ (Fin n)) volume K
          (c.flatClosedZeroPairTest hc A a ha hs ht K D η f) :=
  c.flatCubeIntegralCurrent_eq_intrinsic hc A a ha hs ht K D _ f

end ANNS.CousinData.Cocycle

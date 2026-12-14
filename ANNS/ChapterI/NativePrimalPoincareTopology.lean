module

public import ANNS.ChapterI.NativePrimalFrechetComplex
public import ANNS.ChapterI.NativeCompactPoincareSupport
public import ANNS.ChapterI.NativeCompactSupportTopology

/-! # Compact Poincare duality in the actual C-infinity and LF quotient topologies

The source uses the original primal connection and the coordinate C-infinity
topology. The target is the strong dual of the actual compact-support LF
quotient. The isomorphism is normalized to the original intrinsic integral.
Finite dimensionality and Hausdorffness are proved, not supplied as duality
or closed-range assertions. A triangulation discharges the finite-dimensional
hypotheses in the geometric entry point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance primalPoincareTopologyModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance primalPoincareTopologyModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance primalPoincareTopologyModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance primalPoincareTopologyFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance primalPoincareTopologyTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance primalPoincareTopologyTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance

include O K in
theorem primalFrechet_finite_of_dual_finite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) := by
  let := c.nativeCompactSupportDeRham_finite hc A q
  exact ((c.primalFrechetAlgebraicEquiv hc A p).trans
    (compactSupportPoincareEquivOfFinite c hc A O K p q h)).symm.finiteDimensional

include O K in
theorem primalFrechet_t2_of_dual_finite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    T2Space (c.primalFrechetDeRham hc A p) := by
  let := primalFrechet_finite_of_dual_finite c hc A O K p q h
  let := (c.primalFrechetCohomologyContinuousEquiv hc A p).toLinearEquiv.finiteDimensional
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_t2_of_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p
  exact T2Space.of_injective_continuous
    (c.primalFrechetCohomologyContinuousEquiv hc A p).injective
    (c.primalFrechetCohomologyContinuousEquiv hc A p).continuous

def compactPrimalPoincareContinuousEquivOfFinite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := primalFrechet_finite_of_dual_finite c hc A O K p q h
  let := primalFrechet_t2_of_dual_finite c hc A O K p q h
  let := c.nativeCompactSupportDeRham_finite hc A q
  let := c.nativeCompactSupportDeRham_t2_of_finite hc A q
  exact (((c.primalFrechetAlgebraicEquiv hc A p).trans
    (compactSupportPoincareEquivOfFinite c hc A O K p q h)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem compactPrimalPoincareContinuousEquivOfFinite_integral (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    compactPrimalPoincareContinuousEquivOfFinite c hc A O K p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  change compactSupportPoincareEquivOfFinite c hc A O K p q h
    (c.primalFrechetAlgebraicEquiv hc A p (c.primalFrechetClassOf hc A p α)) _=_
  rw [c.primalFrechetAlgebraicEquiv_classOf,compactSupportPoincareEquivOfFinite_integral]

def compactPrimalPoincareContinuousEquivGoodCover {κ : Type*}
    (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (hcover : s.sup U=⊤) (p q : ℕ) (h : p+q=n) :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.nativeDeRham_finite_topological_good_cover hc A s U hgood hcover q
  let := c.nativeDeRham_finite_topological_good_cover hc A s U hgood hcover (q+1)
  exact compactPrimalPoincareContinuousEquivOfFinite c hc A O K p q h

def compactPrimalPoincareContinuousEquivTriangulation {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n) :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact compactPrimalPoincareContinuousEquivOfFinite c hc A O K p q h

theorem compactPrimalPoincareContinuousEquivTriangulation_integral {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n)
    (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    compactPrimalPoincareContinuousEquivTriangulation c hc A O K T p q h (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact compactPrimalPoincareContinuousEquivOfFinite_integral c hc A O K p q h α η

theorem primalFrechet_finite_triangulation {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p : ℕ) : FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) := by
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_finite_triangulation
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) T p
  exact (c.primalFrechetCohomologyContinuousEquiv hc A p).symm.toLinearEquiv.finiteDimensional

theorem primalFrechet_t2_triangulation {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p : ℕ) : T2Space (c.primalFrechetDeRham hc A p) := by
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_finite_triangulation
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) T p
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_t2_of_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p
  exact T2Space.of_injective_continuous
    (c.primalFrechetCohomologyContinuousEquiv hc A p).injective
    (c.primalFrechetCohomologyContinuousEquiv hc A p).continuous

include O K in
theorem compactPrimalPoincare_finrank {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=
      Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (c.primalFrechetAlgebraicEquiv hc A p).finrank_eq.trans
    (compactSupportPoincare_finrank c hc A O K T p q h)

end ANNS.NativeFixedIntegration

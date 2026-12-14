module

public import ANNS.ChapterI.LocalFlatGaugeScalarCohomology
public import ANNS.ChapterI.NativeIdentityPeriodGeneral
public import ANNS.ChapterI.NativeIdentityPeriodContractible

/-! # Nontrivial flat coefficients on arbitrary simply connected open subsets

Only the open subset is simply connected. Its parallel frame, both auxiliary
atlases, and the scalar period comparison are constructed from the original
manifold and flat cocycle. No adapted-chart containment is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M)

local instance : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def parallelScalarCohomologyEquiv [SimplyConnectedSpace U] (p : ℕ) : Cohomology c hc A U p ≃ₗ[ℂ]
    (Fin r → SimplicialCochains.Cohomology (SmallSingular.singular U) ℂ p) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  let D := NativeIdentityCanonical.atlas M 1 E
  let B : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) :=
    (SmoothBundle.nonempty_adaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))).some
  exact ((c.localFlatGauge U hc).scalarCohomologyComponentsEquiv hc A D p).trans
    (LinearEquiv.piCongrRight (fun _ : Fin r ↦
      (NativeIdentityFlat.openPeriodEquiv (NativeIdentityCanonical.cocycle M 1)
        (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) B U p).trans
        (NativeIdentityFlat.smoothOpenFunctionEquiv (E := E) U p)))

variable [ContractibleSpace U]

theorem contractible_positive (p : ℕ) : Subsingleton (Cohomology c hc A U (p+1)) := by
  let : Subsingleton (SimplicialCochains.Cohomology (SmallSingular.singular U) ℂ (p+1)) :=
    AlgebraicTopology.singularFunctionCohomology_positive U ℂ (p+1) (Nat.succ_ne_zero p)
  exact (parallelScalarCohomologyEquiv c hc A U (p+1)).injective.subsingleton

def contractibleZeroEquiv : Cohomology c hc A U 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  (parallelScalarCohomologyEquiv c hc A U 0).trans
    (LinearEquiv.piCongrRight (fun _ : Fin r ↦ AlgebraicTopology.singularFunctionCohomologyZeroEquiv U ℂ))

theorem contractible_finite (p : ℕ) : FiniteDimensional ℂ (Cohomology c hc A U p) := by
  cases p with
  | zero =>
      exact FiniteDimensional.of_injective (contractibleZeroEquiv c hc A U).toLinearMap
        (contractibleZeroEquiv c hc A U).injective
  | succ p =>
      let : Subsingleton (Cohomology c hc A U (p+1)) := contractible_positive c hc A U p
      infer_instance

theorem contractible_primitive (p : ℕ) (α : Primal.Open.Space A U (p+1))
    (hα : d c hc A U (p+1) α=0) : ∃ β : Primal.Open.Space A U p,d c hc A U p β=α := by
  let : Subsingleton (Cohomology c hc A U (p+1)) := contractible_positive c hc A U p
  exact NonnegativeCohomology.primitive_of_subsingleton (d c hc A U) (d_square c hc A U) p α hα

theorem contractible_finrank_zero : Module.finrank ℂ (Cohomology c hc A U 0)=r := by
  rw [(contractibleZeroEquiv c hc A U).finrank_eq]
  simp

theorem contractible_finrank_positive (p : ℕ) : Module.finrank ℂ (Cohomology c hc A U (p+1))=0 := by
  let : Subsingleton (Cohomology c hc A U (p+1)) := contractible_positive c hc A U p
  exact Module.finrank_zero_of_subsingleton

end ANNS.NativeOpenFlat

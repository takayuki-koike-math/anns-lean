module

public import ANNS.ChapterI.NativePrimalFrechetComplex
public import ANNS.ChapterI.NativeDualHausdorff
public import ANNS.ChapterI.NativeTopologicalGoodCoverDimension

/-!
# Finite-dimensional primal cohomology has its original Hausdorff quotient topology

These results do not assume the base manifold compact. A finite topological good
cover proves the finite-dimensional hypotheses for a possibly nontrivial flat
bundle. The actual primal connection has closed range in the coordinate C-infinity
topology; no cohomology topology is chosen to force this property.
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

namespace ANNS.CousinData.Cocycle
open BundleConnection

section GeneralModel

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance primalFiniteTopologyModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFiniteTopologyModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFiniteTopologyModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance primalFiniteTopologyFiberGroup (k : ℕ) : ∀ x, AddCommGroup
    (DualFormBundle.Fiber (E := E) ((c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) (Fin k) x) := fun _ => inferInstance

theorem primalFrechet_finite_of_algebraic (p : ℕ)
    [FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p)] :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) :=
  (c.primalFrechetAlgebraicEquiv hc A p).symm.finiteDimensional

theorem primalFrechet_t2_of_finite (p : ℕ)
    [FiniteDimensional ℂ (c.primalFrechetDeRham hc A p)] :
    T2Space (c.primalFrechetDeRham hc A p) := by
  let := (c.primalFrechetCohomologyContinuousEquiv hc A p).toLinearEquiv.finiteDimensional
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_t2_of_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p
  exact T2Space.of_injective_continuous
    (c.primalFrechetCohomologyContinuousEquiv hc A p).injective
    (c.primalFrechetCohomologyContinuousEquiv hc A p).continuous

theorem primalFrechetD_range_preimage (p : ℕ) :
    ((c.primalFrechetDCLM hc A p).range : Set (c.primalFrechetForms hc A (p+1))) =
      (c.primalFrechetNativeEquiv hc A (p+1)) ⁻¹'
        ((smoothDCLM (p := p) (c.dualAdaptedCenters hc A)
          ((c.dualLinearCocycle (r := r) hc).nativeConnection
            (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))).range :
          Set (Forms (c.dualAdaptedCenters hc A) (p+1))) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨c.primalFrechetNativeEquiv hc A p x, (c.primalFrechetNativeEquiv_d hc A p x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(c.primalFrechetNativeEquiv hc A p).symm x, ?_⟩
    apply (c.primalFrechetNativeEquiv hc A (p+1)).injective
    change c.primalFrechetNativeEquiv hc A (p+1)
      (c.primalFrechetD hc A p ((c.primalFrechetNativeEquiv hc A p).symm x)) = _
    rw [c.primalFrechetNativeEquiv_d, ContinuousLinearEquiv.apply_symm_apply]
    exact hx

theorem primalFrechetD_range_closed_of_finite (p : ℕ)
    [FiniteDimensional ℂ (c.primalFrechetDeRham hc A (p+1))] :
    IsClosed ((c.primalFrechetDCLM hc A p).range : Set (c.primalFrechetForms hc A (p+1))) := by
  let := (c.primalFrechetCohomologyContinuousEquiv hc A (p+1)).toLinearEquiv.finiteDimensional
  rw [c.primalFrechetD_range_preimage hc A p]
  exact ((c.dualLinearCocycle (r := r) hc).nativeDualD_range_closed_of_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) p).preimage
      (c.primalFrechetNativeEquiv hc A (p+1)).continuous

end GeneralModel

section GoodCover

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s → t.inf U = ⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (hcover : s.sup U = ⊤)

include s U hgood hcover

theorem primalFrechet_finite_good_cover (p : ℕ) :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) := by
  let := NativeFixedIntegration.global_finite_topological_good_cover c hc A s U hgood hcover p
  exact c.primalFrechet_finite_of_algebraic hc A p

theorem primalFrechet_t2_good_cover (p : ℕ) : T2Space (c.primalFrechetDeRham hc A p) := by
  let := c.primalFrechet_finite_good_cover hc A s U hgood hcover p
  exact c.primalFrechet_t2_of_finite hc A p

theorem primalFrechetD_range_closed_good_cover (p : ℕ) :
    IsClosed ((c.primalFrechetDCLM hc A p).range : Set (c.primalFrechetForms hc A (p+1))) := by
  let := c.primalFrechet_finite_good_cover hc A s U hgood hcover (p+1)
  exact c.primalFrechetD_range_closed_of_finite hc A p

end GoodCover

end ANNS.CousinData.Cocycle

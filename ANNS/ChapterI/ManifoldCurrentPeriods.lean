module

public import ANNS.ChapterI.ManifoldCurrentDuality
public import ANNS.ChapterI.IntegerManifoldPeriods

/-! # I.8.51: integration currents give exactly the existing period functional

The current class and the topological de Rham period are constructed from
the same actual smooth singular chain. Their equality under the natural
duality pairing is proved, including chains with integer coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldCompactCurrent
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldDeRham

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (p q : ℕ) (s : NearSimplex E M (p+1) →₀ ℂ) (hs : chainBoundary s=0)

local instance instManifoldCurrentPeriods1 (k : ℕ) : AddCommGroup (smoothDCLM (p := k) A).ker :=
  (smoothDCLM (p := k) A).ker.addCommGroup
local instance instManifoldCurrentPeriods2 (k : ℕ) : Module ℂ (smoothDCLM (p := k) A).ker :=
  (smoothDCLM (p := k) A).ker.module

def integrationCycle : cycles A p q := ⟨chainCurrent A s,by
  apply ContinuousLinearMap.ext
  intro η
  change (-1 : ℂ)^(q+2)*chainCurrent A s (smoothDCLM A η)=0
  rw [cycle_annihilates_exact A s hs,mul_zero]⟩

def integrationClass : Cohomology A p q := Submodule.Quotient.mk (integrationCycle A p q s hs)

theorem pairing_integrationClass : pairing A p q (integrationClass A p q s hs)=period A s hs := by
  apply ContinuousLinearMap.ext
  intro η
  obtain ⟨η,rfl⟩ := (TopologicalCohomology.boundary (smoothDCLM (p := p) A)
    (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)).range.mkQ_surjective η
  rfl

theorem dualityEquiv_integrationClass [T2Space (PositiveCohomology A (p+1))] :
    dualityEquiv A p q (integrationClass A p q s hs)=period A s hs :=
  pairing_integrationClass A p q s hs

omit s hs in
def integerIntegrationClass (z : IntegerManifoldChains.Cycles (E := E) (M := M) p) :
    Cohomology A p q :=
  integrationClass A p q (IntegerManifoldChains.complexify z.val)
    ((IntegerManifoldChains.cycle_iff_complexify z.val).mp z.property)

omit s hs in
theorem pairing_integerIntegrationClass (z : IntegerManifoldChains.Cycles (E := E) (M := M) p) :
    pairing A p q (integerIntegrationClass A p q z)=IntegerManifoldChains.cyclePeriods A p z := by
  rw [integerIntegrationClass,pairing_integrationClass]
  rfl

omit s hs in
theorem dualityEquiv_integerIntegrationClass [T2Space (PositiveCohomology A (p+1))]
    (z : IntegerManifoldChains.Cycles (E := E) (M := M) p) :
    dualityEquiv A p q (integerIntegrationClass A p q z)=IntegerManifoldChains.cyclePeriods A p z :=
  pairing_integerIntegrationClass A p q z

end ANNS.ManifoldCompactCurrent

module

public import ANNS.ChapterI.SmoothSingularChains
public import ANNS.ChapterI.ScalarIntegerCurrents

/-! # ANNS I.8.51 for actual smooth singular cycles

Integration currents and periods use maps on the closed simplex, independent
of extension data. The closed current gives a class in the actual signed
integer complex, and under I.8.50 its image is exactly integration on forms.
Both positive test degrees and the degree-zero endpoint are included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold BigOperators

namespace ANNS.SmoothSingular
open ManifoldExteriorDerivative ManifoldDeRham

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instSmoothSingularPeriodsKerAdd (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance instSmoothSingularPeriodsKerModule (p : ℕ) : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module

def integrationCycle (p q : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.cycles A p q :=
  ⟨chainCurrent A s,current_cycle_closed A s (q+1) hs⟩

def integrationClass (p q : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.Cohomology A p q :=
  Submodule.Quotient.mk (integrationCycle A p q s hs)

def period (p : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0) :
    StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  TopologicalCohomology.pairing (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A)
    (consecutive_d_zero A p) ⟨chainCurrent A s,by
      apply ContinuousLinearMap.ext
      intro η
      change chainCurrent A s (smoothDCLM A η)=0
      rw [chain_stokes,hs,map_zero]
      rfl⟩

theorem period_apply (p : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0)
    (η : (smoothDCLM (p := p+1) A).ker) :
    period A p s hs (Submodule.Quotient.mk η)=chainCurrent A s η.val := rfl

theorem pairing_integrationClass (p q : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.pairing A p q (integrationClass A p q s hs)=period A p s hs := by
  apply ContinuousLinearMap.ext
  intro η
  obtain ⟨η,rfl⟩ := (TopologicalCohomology.boundary (smoothDCLM (p := p) A)
    (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)).range.mkQ_surjective η
  rfl

def integerIntegrationClass (n p : ℕ) (s : Chain E M (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) :=
  (ManifoldCompactCurrent.integerPositiveComparison A n p 0).symm (integrationClass A p 0 s hs)

theorem integerDuality_integrationClass (n p : ℕ)
    [T2Space (ManifoldDeRham.PositiveCohomology A (p+1))]
    (s : Chain E M (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.integerPositiveDuality A n p (integerIntegrationClass A n p s hs)=
      period A p s hs := by
  rw [ManifoldCompactCurrent.integerPositiveDuality_apply,integerIntegrationClass,
    LinearEquiv.apply_symm_apply,pairing_integrationClass]

def zeroPeriod (s : Chain E M 0) : StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  (chainCurrent A s).comp (smoothDCLM (p := 0) A).ker.subtypeL

theorem zeroPeriod_apply (s : Chain E M 0) (η : (smoothDCLM (p := 0) A).ker) :
    zeroPeriod A s η=chainCurrent A s η.val := rfl

def zeroIntegrationClass (q : ℕ) (s : Chain E M 0) : ManifoldCompactCurrent.ZeroCohomology A q :=
  Submodule.Quotient.mk (chainCurrent A s)

theorem zeroPairing_integrationClass (q : ℕ) (s : Chain E M 0) :
    ManifoldCompactCurrent.zeroPairing A q (zeroIntegrationClass A q s)=zeroPeriod A s := rfl

def integerZeroIntegrationClass (n : ℕ) (s : Chain E M 0) :
    ManifoldCompactCurrent.IntegerCohomology A n n :=
  (ManifoldCompactCurrent.integerZeroComparison A n 0).symm (zeroIntegrationClass A 0 s)

theorem integerZeroDuality_integrationClass (n : ℕ) [T2Space (ManifoldDeRham.PositiveCohomology A 0)]
    (s : Chain E M 0) :
    ManifoldCompactCurrent.integerZeroDuality A n (integerZeroIntegrationClass A n s)=zeroPeriod A s := by
  rw [ManifoldCompactCurrent.integerZeroDuality_apply,integerZeroIntegrationClass,
    LinearEquiv.apply_symm_apply,zeroPairing_integrationClass]

end ANNS.SmoothSingular

module

public import ANNS.ChapterI.CurrentQuotientComparison
public import ANNS.ChapterI.ManifoldCurrentHomology
public import ANNS.ChapterI.FormDegreeBounds

/-! # A single signed integer complex for native scalar compact currents

Test degree p occurs at geometric degree n-p. Its homology is identified
with the established actual signed current quotients, including p=0.
The duality maps are the existing evaluation pairings on representatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldCompactCurrent
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instScalarIntegerModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instScalarIntegerModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instScalarIntegerModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instScalarIntegerFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance instScalarIntegerAdd : ∀ p,AddCommGroup (SmoothForms (m := p) A) := fun _ ↦ inferInstance
local instance instScalarIntegerModule : ∀ p,Module ℂ (SmoothForms (m := p) A) := fun _ ↦ inferInstance
local instance instScalarIntegerTopology : ∀ p,TopologicalSpace (SmoothForms (m := p) A) := fun _ ↦ inferInstance
local instance instScalarIntegerConstSMul : ∀ p,ContinuousConstSMul ℂ (SmoothForms (m := p) A) := fun _ ↦ inferInstance
local instance instScalarIntegerTopAdd : ∀ p,IsTopologicalAddGroup (SmoothForms (m := p) A) := fun _ ↦ inferInstance

def integerComplex (n : ℕ) := ContinuousDualComplex.integerComplex
  (fun p ↦ smoothDCLM (p := p) A) (ManifoldDeRham.consecutive_d_zero A) n

abbrev IntegerCohomology (n : ℕ) (q : ℤ) := (integerComplex A n).homology q

def integerPositiveComparison (n p q : ℕ) : IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
    Cohomology A p q :=
  (ContinuousDualComplex.integerUnsignedEquiv _ _ n (p+1)).trans
    (ContinuousDualComplex.successorSignedEquiv _ _ p _ _
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def integerPositiveDuality (n p : ℕ) [T2Space (ManifoldDeRham.PositiveCohomology A (p+1))] :
    IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
      StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  (integerPositiveComparison A n p 0).trans (dualityEquiv A p 0)

theorem integerPositiveDuality_apply (n p : ℕ)
    [T2Space (ManifoldDeRham.PositiveCohomology A (p+1))]
    (z : IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ))) :
    integerPositiveDuality A n p z=pairing A p 0 (integerPositiveComparison A n p 0 z) := rfl

def integerZeroComparison (n q : ℕ) : IntegerCohomology A n n ≃ₗ[ℂ] ZeroCohomology A q :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n 0 n (sub_zero _)).trans
    (ContinuousDualComplex.zeroSignedEquiv _ _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def integerZeroDuality (n : ℕ) [T2Space (ManifoldDeRham.PositiveCohomology A 0)] :
    IntegerCohomology A n n ≃ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  (integerZeroComparison A n 0).trans (zeroDualityEquiv A 0)

theorem integerZeroDuality_apply (n : ℕ) [T2Space (ManifoldDeRham.PositiveCohomology A 0)]
    (z : IntegerCohomology A n n) :
    integerZeroDuality A n z=zeroPairing A 0 (integerZeroComparison A n 0 z) := rfl

theorem integerCohomology_above (n : ℕ) (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (IntegerCohomology A n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

theorem integerCohomology_below (q : ℤ) (hq : q<0) :
    Subsingleton (IntegerCohomology A (Module.finrank ℝ E) q) :=
  ContinuousDualComplex.integerHomology_below _ _ _ (FormDegreeBounds.bundleForms_subsingleton A) q hq

end ANNS.ManifoldCompactCurrent

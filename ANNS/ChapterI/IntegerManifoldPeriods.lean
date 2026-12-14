module

public import ANNS.ChapterI.IntegerManifoldChains
public import ANNS.ChapterI.ManifoldHomologyPeriods

/-! # I.8.41: periods on integer smooth homology and de Rham cohomology

The integer chain boundary is the actual signed face boundary. Integration
is a continuous complex-linear functional in the de Rham class and is
well-defined on the integer homology class. Degree zero is treated too.
No comparison with ordinary continuous singular homology is assumed here.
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

namespace ANNS.IntegerManifoldChains
open ManifoldSimplexCurrents ManifoldExteriorDerivative

def descendIntegerPeriods {C V : Type*} [AddCommGroup C] [Module ℤ C]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (B : Submodule ℤ C) (L : C →ₗ[ℤ] StrongDual ℂ V)
    (h : B ≤ L.ker) : C ⧸ B → StrongDual ℂ V := fun q ↦ B.liftQ L h q

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance {p : ℕ} :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance {p : ℕ} :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance {p : ℕ} :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance {p : ℕ} :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

local instance {p : ℕ} : AddCommGroup (Cycles (E := E) (M := M) p) :=
  (Cycles (E := E) (M := M) p).addCommGroup
local instance {p : ℕ} : Module ℤ (Cycles (E := E) (M := M) p) :=
  (Cycles (E := E) (M := M) p).module

local instance {p : ℕ} : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance {p : ℕ} : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module

def integerCurrent {p : ℕ} : Chain (E := E) (M := M) p →ₗ[ℤ]
    StrongDual ℂ (SmoothForms (m := p) A) :=
  ((chainCurrent A).restrictScalars ℤ).comp complexify

theorem integerCurrent_single {p : ℕ} (σ : NearSimplex E M p) (z : ℤ)
    (η : SmoothForms (m := p) A) :
    integerCurrent A (Finsupp.single σ z) η=(z : ℂ)*current A σ η := by
  change chainCurrent A (complexify (Finsupp.single σ z)) η=_
  rw [complexify_single,chainCurrent_single]
  rfl

theorem integer_stokes {p : ℕ} (s : Chain (E := E) (M := M) (p+1))
    (η : SmoothForms (m := p) A) :
    integerCurrent A s (smoothDCLM A η)=integerCurrent A (boundary s) η := by
  change chainCurrent A (complexify s) (smoothDCLM A η)=chainCurrent A (complexify (boundary s)) η
  rw [complexify_boundary,chain_stokes]

def complexCycles (p : ℕ) : Cycles (E := E) (M := M) p →ₗ[ℤ]
    ManifoldDeRham.positiveCycles (E := E) (M := M) p where
  toFun s := ⟨complexify s.val,(cycle_iff_complexify s.val).mp s.property⟩
  map_add' s t := Subtype.ext (complexify.map_add s.val t.val)
  map_smul' z s := Subtype.ext (map_zsmul complexify z s.val)

def cyclePeriods (p : ℕ) : Cycles (E := E) (M := M) p →ₗ[ℤ]
    StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  ((ManifoldDeRham.cyclePeriods A p).restrictScalars ℤ).comp (complexCycles p)

theorem cyclePeriods_apply (p : ℕ) (s : Cycles (E := E) (M := M) p)
    (η : (smoothDCLM (p := p+1) A).ker) :
    cyclePeriods A p s (Submodule.Quotient.mk η)=integerCurrent A s.val η.val := rfl

def homologyPeriod (p : ℕ) : Homology (E := E) (M := M) p →
    StrongDual ℂ (ManifoldDeRham.PositiveCohomology A p) :=
  descendIntegerPeriods (positiveBoundary (E := E) (M := M) p).range (cyclePeriods A p) (by
    rintro _ ⟨b,rfl⟩
    apply ContinuousLinearMap.ext
    intro q
    obtain ⟨η,rfl⟩ := (TopologicalCohomology.boundary (smoothDCLM (p := p) A)
      (smoothDCLM (p := p+1) A) (ManifoldDeRham.consecutive_d_zero A p)).range.mkQ_surjective q
    change chainCurrent A (complexify (boundary b)) η.val=0
    rw [complexify_boundary,ManifoldDeRham.boundary_annihilates_closed A _ η.val η.property])

theorem homologyPeriod_apply (p : ℕ) (s : Cycles (E := E) (M := M) p)
    (η : (smoothDCLM (p := p+1) A).ker) :
    homologyPeriod A p (Submodule.Quotient.mk s) (Submodule.Quotient.mk η)=
      integerCurrent A s.val η.val := rfl

def zeroCyclePeriods : Chain (E := E) (M := M) 0 →ₗ[ℤ]
    StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  ((ManifoldDeRham.zeroCyclePeriods A).restrictScalars ℤ).comp complexify

def homologyPeriodZero : ZeroHomology (E := E) (M := M) →
    StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  descendIntegerPeriods (boundary (E := E) (M := M) (n := 0)).range (zeroCyclePeriods A) (by
    rintro _ ⟨b,rfl⟩
    apply ContinuousLinearMap.ext
    intro η
    change chainCurrent A (complexify (boundary b)) η.val=0
    rw [complexify_boundary,ManifoldDeRham.boundary_annihilates_closed A _ η.val η.property])

theorem homologyPeriodZero_apply (s : Chain (E := E) (M := M) 0)
    (η : (smoothDCLM (p := 0) A).ker) :
    homologyPeriodZero A (Submodule.Quotient.mk s) η=integerCurrent A s η.val := rfl

end ANNS.IntegerManifoldChains

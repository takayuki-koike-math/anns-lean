module

public import ANNS.ChapterI.ManifoldDeRhamPeriods
public import ANNS.ChapterI.ManifoldChainComplex

/-! # I.8.41: integration on both actual quotient spaces

The smooth face-chain homology is ker(boundary)/im(boundary), with the
combinatorial square-zero theorem. Integration descends to it and to the
topological de Rham quotient simultaneously. Comparison with ordinary
singular homology is a separate, still unproved assertion.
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

namespace ANNS.ManifoldDeRham
open ManifoldSimplexCurrents ManifoldExteriorDerivative

def descendPeriods {C V : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (B : Submodule ℂ C) (L : C →ₗ[ℂ] StrongDual ℂ V) (h : B ≤ L.ker) :
    C ⧸ B →ₗ[ℂ] StrongDual ℂ V := B.liftQ L h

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

local instance {p : ℕ} : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance {p : ℕ} : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module

abbrev positiveCycles (p : ℕ) := (chainBoundary (E := E) (M := M) (n := p)).ker

local instance {p : ℕ} : AddCommGroup (positiveCycles (E := E) (M := M) p) :=
  (positiveCycles (E := E) (M := M) p).addCommGroup
local instance {p : ℕ} : Module ℂ (positiveCycles (E := E) (M := M) p) :=
  (positiveCycles (E := E) (M := M) p).module

def positiveBoundary (p : ℕ) : (NearSimplex E M (p+2) →₀ ℂ) →ₗ[ℂ] positiveCycles (E := E) (M := M) p :=
  (chainBoundary (n := p+1)).codRestrict _ (fun s ↦ chainBoundary_square s)

abbrev PositiveHomology (p : ℕ) :=
  positiveCycles (E := E) (M := M) p ⧸ (positiveBoundary (E := E) (M := M) p).range

def cycleCurrentToDualCycle (p : ℕ) : positiveCycles (E := E) (M := M) p →ₗ[ℂ]
    TopologicalCohomology.dualCycles (smoothDCLM (p := p) A) :=
  ((chainCurrent (m := p+1) A).comp (positiveCycles (E := E) (M := M) p).subtype).codRestrict _ (by
    intro s
    apply ContinuousLinearMap.ext
    intro η
    exact cycle_annihilates_exact A s.val s.property η)

def cyclePeriods (p : ℕ) : positiveCycles (E := E) (M := M) p →ₗ[ℂ]
    StrongDual ℂ (PositiveCohomology A p) :=
  (TopologicalCohomology.pairing (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A)
    (consecutive_d_zero A p)).comp (cycleCurrentToDualCycle A p)

theorem cyclePeriods_apply (p : ℕ) (s : positiveCycles (E := E) (M := M) p)
    (η : (smoothDCLM (p := p+1) A).ker) :
    cyclePeriods A p s (Submodule.Quotient.mk η)=chainCurrent A s.val η.val := rfl

def homologyPeriod (p : ℕ) : PositiveHomology (E := E) (M := M) p →ₗ[ℂ]
    StrongDual ℂ (PositiveCohomology A p) :=
  descendPeriods (positiveBoundary (E := E) (M := M) p).range (cyclePeriods A p) (by
    rintro _ ⟨b,rfl⟩
    apply ContinuousLinearMap.ext
    intro q
    obtain ⟨η,rfl⟩ := (TopologicalCohomology.boundary (smoothDCLM (p := p) A)
      (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)).range.mkQ_surjective q
    exact boundary_annihilates_closed A b η.val η.property)

theorem homologyPeriod_apply (p : ℕ) (s : positiveCycles (E := E) (M := M) p)
    (η : (smoothDCLM (p := p+1) A).ker) :
    homologyPeriod A p (Submodule.Quotient.mk s) (Submodule.Quotient.mk η)=
      chainCurrent A s.val η.val := rfl

abbrev ZeroHomology := (NearSimplex E M 0 →₀ ℂ) ⧸ (chainBoundary (E := E) (M := M) (n := 0)).range

def zeroCyclePeriods : (NearSimplex E M 0 →₀ ℂ) →ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker where
  toFun := periodZero A
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro η
    change chainCurrent A (s+t) η.val=chainCurrent A s η.val+chainCurrent A t η.val
    exact congrArg (fun T : StrongDual ℂ (SmoothForms (m := 0) A) ↦ T η.val)
      ((chainCurrent (m := 0) A).map_add s t)
  map_smul' c s := by
    apply ContinuousLinearMap.ext
    intro η
    change chainCurrent A (c • s) η.val=c • chainCurrent A s η.val
    exact congrArg (fun T : StrongDual ℂ (SmoothForms (m := 0) A) ↦ T η.val)
      ((chainCurrent (m := 0) A).map_smul c s)

def homologyPeriodZero : ZeroHomology (E := E) (M := M) →ₗ[ℂ]
    StrongDual ℂ (smoothDCLM (p := 0) A).ker := by
  refine descendPeriods (chainBoundary (E := E) (M := M) (n := 0)).range (zeroCyclePeriods A) ?_
  rintro _ ⟨b,rfl⟩
  apply ContinuousLinearMap.ext
  intro η
  exact boundary_annihilates_closed A b η.val η.property

theorem homologyPeriodZero_apply (s : NearSimplex E M 0 →₀ ℂ)
    (η : (smoothDCLM (p := 0) A).ker) :
    homologyPeriodZero A (Submodule.Quotient.mk s) η=chainCurrent A s η.val := rfl

end ANNS.ManifoldDeRham

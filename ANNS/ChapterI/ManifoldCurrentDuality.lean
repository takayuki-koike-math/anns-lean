module

public import ANNS.ChapterI.FrechetCohomologyDuality
public import ANNS.ChapterI.SignedDualCohomology
public import ANNS.ChapterI.ManifoldDeRhamPeriods
public import ANNS.ChapterI.ManifoldExteriorCoverChanges
public import ANNS.ChapterI.SmoothBundleSeminorms

/-! # I.8.50 for genuine scalar compact currents on a manifold

The complex is built from the actual strong duals of the Frechet spaces
of smooth tangent forms. Its differential agrees with the signed current
differential already constructed. The pairing descends to actual quotients;
Hausdorffness of the next de Rham group proves it is an isomorphism.

Here p+1 is the test-form degree, and q+1 is the current degree. For the
dimension convention in ANNS one sets (p+1)+(q+1)=dim M. The unsigned dual
comparison is valid independently of this bookkeeping equality.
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
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldDeRham TopologicalCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldCurrentDuality1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldCurrentDuality2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldCurrentDuality3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldCurrentDuality4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instManifoldCurrentDuality5 (p : ℕ) : IsUniformAddGroup (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instManifoldCurrentDuality6 (p : ℕ) : CompleteSpace (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_complete
local instance instManifoldCurrentDuality7 (p : ℕ) : FirstCountableTopology (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_firstCountable
local instance instManifoldCurrentDuality8 (p : ℕ) : ContinuousSMul ℝ (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instManifoldCurrentDuality9 (p : ℕ) : PolynormableSpace ℂ (SmoothForms (m := p) A) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance instManifoldCurrentDuality10 (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance instManifoldCurrentDuality11 (p : ℕ) : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module

abbrev cycles (p q : ℕ) := signedCycles (smoothDCLM (p := p) A) ((-1 : ℂ)^(q+2))

def boundary (p q : ℕ) : StrongDual ℂ (SmoothForms (m := p+2) A) →L[ℂ] cycles A p q :=
  signedBoundary (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)
    ((-1 : ℂ)^(q+2)) ((-1 : ℂ)^(q+1))

abbrev Cohomology (p q : ℕ) := SignedDualCohomology
  (smoothDCLM (p := p) A) (smoothDCLM (p := p+1) A) (consecutive_d_zero A p)
    ((-1 : ℂ)^(q+2)) ((-1 : ℂ)^(q+1))

theorem mem_cycles_iff (p q : ℕ) (T : StrongDual ℂ (SmoothForms (m := p+1) A)) :
    T ∈ cycles A p q ↔ compactCurrentD (p := p) A (q+1) T=0 := Iff.rfl

theorem boundary_val (p q : ℕ) (T : StrongDual ℂ (SmoothForms (m := p+2) A)) :
    (boundary A p q T).val=compactCurrentD (p := p+1) A q T := rfl

def pairing (p q : ℕ) : Cohomology A p q →ₗ[ℂ] StrongDual ℂ (PositiveCohomology A p) :=
  signedPairing _ _ (consecutive_d_zero A p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem pairing_mk (p q : ℕ) (T : cycles A p q) (η : (smoothDCLM (p := p+1) A).ker) :
    pairing A p q (Submodule.Quotient.mk T) (Submodule.Quotient.mk η)=T.val η.val := rfl

def dualityEquiv (p q : ℕ) [T2Space (PositiveCohomology A (p+1))] :
    Cohomology A p q ≃ₗ[ℂ] StrongDual ℂ (PositiveCohomology A p) :=
  (signedDualEquiv _ _ (consecutive_d_zero A p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).trans
    (TopologicalCohomology.dualityEquiv _ _ (smoothDCLM (p := p+2) A)
      (consecutive_d_zero A p) (consecutive_d_zero A (p+1)))

theorem dualityEquiv_apply (p q : ℕ) [T2Space (PositiveCohomology A (p+1))]
    (z : Cohomology A p q) : dualityEquiv A p q z=pairing A p q z := rfl

def finiteNextDualityEquiv (p q : ℕ) [FiniteDimensional ℂ (PositiveCohomology A (p+1))] :
    Cohomology A p q ≃ₗ[ℂ] StrongDual ℂ (PositiveCohomology A p) :=
  (signedDualEquiv _ _ (consecutive_d_zero A p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).trans
    (TopologicalCohomology.finiteNextDualityEquiv _ _ (smoothDCLM (p := p+2) A)
      (consecutive_d_zero A p) (consecutive_d_zero A (p+1)))

end ANNS.ManifoldCompactCurrent

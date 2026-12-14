module

public import ANNS.ChapterI.NativeDualTranspose
public import ANNS.ChapterI.FormDegreeBounds
public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # I.8.53. Top endpoint and closed range for the de Rham complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection FlatBundleCurrents CategoryTheory

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance instNativeClosedCohomology1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeClosedCohomology2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeClosedCohomology3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instNativeClosedCohomology4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance instNativeClosedCohomology5 : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance instNativeClosedCohomology6 : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance

local instance instNativeClosedCohomology7 : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance

theorem nativeDeRham_vanishes (p : ℕ) (hp : Module.finrank ℝ E < p) :
    Subsingleton (c.nativeDeRham hc A p) := by
  let := FormDegreeBounds.bundleForms_subsingleton A p hp
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := (c.nativeDualClassOf_isQuotientMap hc A p).surjective x
  obtain ⟨b,rfl⟩ := (c.nativeDualClassOf_isQuotientMap hc A p).surjective y
  exact congrArg _ (Subtype.ext (Subsingleton.elim a.val b.val))

theorem nativeDeRham_t2_above (p : ℕ) (hp : Module.finrank ℝ E < p) :
    T2Space (c.nativeDeRham hc A p) := by
  let := c.nativeDeRham_vanishes hc A p hp
  infer_instance

/-- The actual image of d is closed when the cohomology in the target is Hausdorff. -/
theorem nativeDualD_range_closed_of_t2 (p : ℕ) [T2Space (c.nativeDeRham hc A (p+1))] :
    IsClosed ((smoothDCLM (p := p) A (c.nativeConnection hc A)).range : Set (Forms A (p+1))) :=
  TopologicalCohomology.range_closed_of_hausdorff
    (smoothDCLM (p := p) A (c.nativeConnection hc A))
    (smoothDCLM (p := p+1) A (c.nativeConnection hc A)) (c.nativeConnection_square hc A p)

end ANNS.CousinData.Cocycle

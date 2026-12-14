module

public import ANNS.ChapterI.BundleWedgePairing
public import ANNS.ChapterI.BundleWedgeCurrents

/-! # The signed wedge on currents extends the actual exterior product of locally L¹ forms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p q k : ℕ}

local instance instRegActModelGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegActModelComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegActModelReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegActFiberGroup (p : ℕ) :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance instRegActTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instRegActTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instRegActTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)

variable (v : Module.Basis (Fin (p+k+q)) ℝ E)
    (b : Primal.Section (E := E) (B := B) k)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (hb : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate b j) (A.chart j).target μ)

variable [Measure.IsAddHaarMeasure μ] [T2Space M] [SigmaCompactSpace M]
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

/-- Multiplication by a smooth scalar p-form preserves the regular currents
and represents the original wedge with an arbitrary locally L¹ k-form. -/
theorem currentAction_regular :
    currentAction A a ha K k
      (A.formCurrent (actionRightBasis (p := p) (k := k) (q := q) v) b μ hb O K) =
    A.formCurrent (actionLeftBasis (p := p) (k := k) (q := q) v) (primalWedge a b) μ
      (action_locallyIntegrable A a ha b μ hb) O K := by
  apply ContinuousLinearMap.ext
  intro f
  let L := (A.formCover (Fin q)).sectionCarrier f
  have hf := (A.formCover (Fin q)).sectionCarrier_supported f
  have hg : (testAction A a ha K f).val ∈ (A.formCover (Fin (p+q))).supported L :=
    smoothAction_supported A a ha f.val hf
  rw [currentAction_apply,A.formCurrent_apply _ _ _ _ _ K _ L hg,
    A.formCurrent_apply _ _ _ _ _ K _ L hf,testAction_glue]
  unfold SmoothBundle.CoordinateCover.formIntegral
  rw [action_pairing A a v b,OrientedAtlasIntegral.integral_smul]
  rfl

end ANNS.BundleConnection

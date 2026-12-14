module

public import ANNS.ChapterI.AdaptedFormCurrents
public import ANNS.ChapterI.NativeOpenCompactExtension
public import ANNS.ChapterI.BundleOpenTestEquiv

/-! # Native smooth forms give regular currents linearly and locally

The map is the existing intrinsic wedge-integral current. Agreement of
the primal forms on the support of a test is enough for equal evaluation;
no integrability or extension assertion about arbitrary local forms is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeRegularCurrent
open BundleConnection.Primal ExteriorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

local instance (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin k) x) := fun _ ↦ inferInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem locallyIntegrable (α : Forms A p) (j : A.Index) :
    LocallyIntegrableOn (coordinate A α.val j) (A.chart j).target μ :=
  (α.property j).continuousOn.locallyIntegrableOn (A.chart j).open_target.measurableSet

def kernelLM : Forms A p →ₗ[ℂ] (A.formCover (Fin q)).integrableKernels μ where
  toFun α := ⟨A.formKernel b α.val,A.formKernel_locallyIntegrable b α.val μ
    (locallyIntegrable A μ α),A.formKernel_compatible b α.val⟩
  map_add' α β := by
    apply Subtype.ext
    funext j y
    change finiteModelKernel b (coordinateLM A j (α.val+β.val) y)=_
    rw [map_add,Pi.add_apply,map_add]
    rfl
  map_smul' z α := by
    apply Subtype.ext
    funext j y
    change finiteModelKernel b (coordinateLM A j (z • α.val) y)=_
    rw [map_smul,Pi.smul_apply,map_smul]
    rfl

def regularLM (K : CompactExhaustion M) : Forms A p →ₗ[ℂ]
    StrongDual ℂ ((A.formCover (Fin q)).TestSpace K) :=
  ((A.formCover (Fin q)).kernelCurrentLinear μ O K).comp (kernelLM A b μ)

theorem regularLM_apply (K : CompactExhaustion M) (α : Forms A p)
    (f : (A.formCover (Fin q)).TestSpace K) (L : Compacts M)
    (hf : f.val ∈ (A.formCover (Fin q)).supported L) :
    regularLM A b μ O K α f=
      A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue f.val) μ O L :=
  A.formCurrent_apply b α.val μ (locallyIntegrable A μ α) O K f L hf

omit [Measure.IsAddHaarMeasure μ] in
theorem integral_congr_on_support (α β : Section (E := E) (B := B) p)
    (f : BundleConnection.Forms A q) (L : Compacts M)
    (hf : f ∈ (A.formCover (Fin q)).supported L) (hαβ : ∀ x ∈ L,α x=β x) :
    A.coefficientCover.formIntegral b α ((A.formCover (Fin q)).glue f) μ O L=
      A.coefficientCover.formIntegral b β ((A.formCover (Fin q)).glue f) μ O L := by
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
  by_cases hx : (A.chart j).symm y ∈ L
  · change wedgeAlgebraic (coordinate A α j y) _ b=wedgeAlgebraic (coordinate A β j y) _ b
    rw [Open.coordinate_congr_at A α β j y (hαβ _ hx)]
  · exact ((A.coefficientCover.pairedFormCoefficients_supported b α
      ((A.formCover (Fin q)).glue f) L hf) j y hy hx).trans
        (((A.coefficientCover.pairedFormCoefficients_supported b β
          ((A.formCover (Fin q)).glue f) L hf) j y hy hx).symm)

theorem regularLM_locality (K : CompactExhaustion M) (α β : Forms A p)
    (f : (A.formCover (Fin q)).TestSpace K) (L : Compacts M)
    (hf : f.val ∈ (A.formCover (Fin q)).supported L) (hαβ : ∀ x ∈ L,α.val x=β.val x) :
    regularLM A b μ O K α f=regularLM A b μ O K β f := by
  rw [regularLM_apply A b μ O K α f L hf,regularLM_apply A b μ O K β f L hf]
  exact integral_congr_on_support A b μ O α.val β.val f.val L hf hαβ

end ANNS.NativeRegularCurrent

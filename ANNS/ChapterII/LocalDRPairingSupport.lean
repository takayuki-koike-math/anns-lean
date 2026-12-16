module

public import ANNS.ChapterII.LocalDRCutoff
public import ANNS.ChapterI.NativeOpenChartIntegral

/-! # ANNS II.3.65, II.3.73. Compute the paired integral using the support of the first factor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold

namespace SupportedPairing
open BundleConnection.Primal ExteriorPairing NativeRegularCurrent


variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type} [∀ x,NormedAddCommGroup (B x)]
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


variable (α : Forms A p) (S : Compacts M) (hS : ∀ x ∉ S, α.val x = 0)

include hS in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem supported (η : BundleConnection.Forms A q) :
    OrientedAtlasIntegral.Supported A.chart S
      (A.coefficientCover.pairedFormCoefficients b α.val ((A.formCover (Fin q)).glue η)) := by
  intro j y _ hx
  have z : A.coefficientCover.formCoordinate α.val j y = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [SmoothBundle.CoordinateCover.formCoordinate_apply,hS _ hx]
    exact map_zero _
  change wedgeAlgebraic (A.coefficientCover.formCoordinate α.val j y) _ b = 0
  rw [z,← coefficient_eq_wedge,map_zero]
  rfl

include hS
omit [Measure.IsAddHaarMeasure μ] in
theorem congr_test (η ξ : BundleConnection.Forms A q)
    (he : ∀ x ∈ S, (A.formCover (Fin q)).glue η x = (A.formCover (Fin q)).glue ξ x) :
    A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue η) μ O S =
      A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue ξ) μ O S := by
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
  by_cases hx : (A.chart j).symm y ∈ S
  · have ez : A.coefficientCover.dualFormCoordinate ((A.formCover (Fin q)).glue η) j y =
        A.coefficientCover.dualFormCoordinate ((A.formCover (Fin q)).glue ξ) j y := by
      ext v z
      rw [SmoothBundle.CoordinateCover.dualFormCoordinate_apply,
        SmoothBundle.CoordinateCover.dualFormCoordinate_apply,he _ hx]
    change wedgeAlgebraic _ (A.coefficientCover.dualFormCoordinate
      ((A.formCover (Fin q)).glue η) j y) b = _
    rw [ez]
    rfl
  · exact (supported A b α S hS η j y hy hx).trans (supported A b α S hS ξ j y hy hx).symm

theorem regular_test (K : CompactExhaustion M) (f : (A.formCover (Fin q)).TestSpace K) :
    regularLM A b μ O K α f =
      A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue f.val) μ O S := by
  let u := ((A.formCover (Fin q)).openTopEquiv K).symm f
  let L := (A.formCover (Fin q)).openCarrier ⊤ u
  have hf : f.val ∈ (A.formCover (Fin q)).supported L :=
    (A.formCover (Fin q)).openCarrier_supported ⊤ u
  rw [regularLM_apply A b μ O K α f L hf]
  exact OrientedAtlasIntegral.integral_support_independent A.chart μ O L S _
    (A.coefficientCover.pairedFormCoefficients_locallyIntegrable b α.val
      ((A.formCover (Fin q)).glue f.val) μ (NativeRegularCurrent.locallyIntegrable A μ α)
      (fun k ↦ (BundleConnection.coordinate_smooth A f.val k).continuousOn))
    (A.coefficientCover.pairedFormCoefficients_supported b α.val
      ((A.formCover (Fin q)).glue f.val) L hf)
    (supported A b α S hS f.val)
    (A.coefficientCover.pairedFormCoefficients_compatible b α.val ((A.formCover (Fin q)).glue f.val))

theorem evaluate (K : CompactExhaustion M)
    (T : StrongDual ℂ (BundleConnection.Forms A q))
    (hT : ∀ f : (A.formCover (Fin q)).OpenTestSpace ⊤,
      T f.val = regularLM A b μ O K α ((A.formCover (Fin q)).openTopEquiv K f))
    (η : BundleConnection.Forms A q) :
    T η = A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue η) μ O S := by
  let C := A.formCover (Fin q)
  obtain ⟨L,hL⟩ := OpenCurrents.functional_support C T
  obtain ⟨u,hu⟩ := OpenCurrents.exists_cut C (L ⊔ S)
  have hz := hL _ (fun x hx ↦ hu η x (show x ∈ L ⊔ S from Or.inl hx))
  rw [map_sub,sub_eq_zero] at hz
  refine hz.trans ((hT (u η)).trans ((regular_test A b μ O α S hS K _).trans ?_))
  apply congr_test A b μ O α S hS
  intro x hx
  have he := (hu η x (show x ∈ L ⊔ S from Or.inr hx)).self_of_nhds
  change C.globalEvaluation x (η - (u η).val) = 0 at he
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

end SupportedPairing

end ANNS.ChapterII.LocalDeRham

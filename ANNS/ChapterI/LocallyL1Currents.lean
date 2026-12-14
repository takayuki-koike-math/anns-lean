module

public import ANNS.ChapterI.RegularScalarCurrents
public import ANNS.ChapterI.LocallyLp

/-! # The canonical injective map from actual local L1 classes to scalar currents -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace ANNS.LocalLp

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]

theorem on_one_iff_locallyIntegrableOn (f : X → F) (μ : Measure X) (U : Set X) :
    On f 1 μ U ↔ LocallyIntegrableOn f U μ := by
  simp only [On,LocallyIntegrableOn,IntegrableAtFilter,IntegrableOn,memLp_one_iff_integrable]

theorem on_one_univ_iff_locallyIntegrable (f : X → F) (μ : Measure X) :
    On f 1 μ univ ↔ LocallyIntegrable f μ :=
  (on_one_iff_locallyIntegrableOn f μ univ).trans locallyIntegrableOn_univ

end ANNS.LocalLp

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    (C : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))
    (μ : Measure M) (K : CompactExhaustion M)

def localL1Current : LocalLp.classes 1 μ univ →ₗ[ℂ] C.ScalarCurrents K where
  toFun f := C.densityCurrent μ f.val
    ((LocalLp.on_one_univ_iff_locallyIntegrable f.val μ).mp f.property) K
  map_add' f g := by
    ext φ
    change (∫ x, (f+g).val x * C.scalarFunction φ.val x ∂μ) =
      (∫ x,f.val x * C.scalarFunction φ.val x ∂μ) + ∫ x,g.val x * C.scalarFunction φ.val x ∂μ
    rw [← integral_add
      (C.density_mul_test_integrable μ f.val
        ((LocalLp.on_one_univ_iff_locallyIntegrable f.val μ).mp f.property) φ)
      (C.density_mul_test_integrable μ g.val
        ((LocalLp.on_one_univ_iff_locallyIntegrable g.val μ).mp g.property) φ)]
    apply integral_congr_ae
    have he : (f+g).val =ᵐ[μ] fun x ↦ f.val x+g.val x := by
      exact (show μ ≪ μ.restrict univ from by rw [Measure.restrict_univ]).ae_le (AEEqFun.coeFn_add f.val g.val)
    filter_upwards [he] with x hx
    simp only [hx,add_mul]
  map_smul' a f := by
    ext φ
    change (∫ x, (a • f).val x * C.scalarFunction φ.val x ∂μ) =
      a • ∫ x,f.val x * C.scalarFunction φ.val x ∂μ
    rw [← integral_smul]
    apply integral_congr_ae
    have he : (a • f).val =ᵐ[μ] fun x ↦ a • f.val x := by
      exact (show μ ≪ μ.restrict univ from by rw [Measure.restrict_univ]).ae_le (AEEqFun.coeFn_smul a f.val)
    filter_upwards [he] with x hx
    simp only [hx,smul_mul_assoc]

theorem localL1Current_apply (f : LocalLp.classes 1 μ univ) (φ : C.TestSpace K) :
    C.localL1Current μ K f φ = ∫ x,f.val x * C.scalarFunction φ.val x ∂μ := rfl

/-- The canonical map really embeds the a.e. quotient; representatives are not identified pointwise. -/
theorem localL1Current_injective [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] : Injective (C.localL1Current μ K) := by
  intro f g h
  apply Subtype.ext
  apply AEEqFun.ext
  have he := (C.densityCurrent_eq_iff_ae μ f.val
    ((LocalLp.on_one_univ_iff_locallyIntegrable f.val μ).mp f.property)
    ((LocalLp.on_one_univ_iff_locallyIntegrable g.val μ).mp g.property) K).mp h
  exact (Measure.restrict_le_self.absolutelyContinuous).ae_le he

end ANNS.SmoothBundle.CoordinateCover

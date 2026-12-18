module

public import ANNS.ChapterIII.PositiveMatrixCurrent
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # ANNS III.2.82. Riesz extension from any majorizing linear space of tests, and the representing measure. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory MeasureTheory.Measure Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

variable {n : ℕ} {Ω : Opens (H n)}

theorem majorizing_extension {D E : Type} [AddCommGroup D] [Module ℝ D]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    (ι : D →ₗ[ℝ] E) (hi : Injective ι) (hm : ∀ y : E, ∃ x,0 ≤ ι x + y)
    (L : D →ₗ[ℝ] ℝ) (hp : ∀ x,0 ≤ ι x → 0 ≤ L x) :
    ∃ g : E →ₚ[ℝ] ℝ,∀ x,g (ι x) = L x := by
  let e := LinearEquiv.ofInjective ι hi
  let l : E →ₗ.[ℝ] ℝ := ⟨ι.range,L.comp e.symm.toLinearMap⟩
  have he (x : D) : l (e x) = L x := by
    change L (e.symm (e x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have h : ∀ x : l.domain, (x:E) ∈ PointedCone.positive ℝ E → 0 ≤ l x := by
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [he]
    exact hp z
  have h' : ∀ y : E,∃ x : l.domain,(x:E)+y ∈ PointedCone.positive ℝ E := by
    intro y
    obtain ⟨x,hx⟩ := hm y
    exact ⟨e x,hx⟩
  obtain ⟨g,hg,hp'⟩ := riesz_extension _ l h h'
  exact ⟨PositiveLinearMap.mk₀ g hp',fun x ↦ (hg (e x)).trans (he x)⟩

theorem representation {D X : Type} [AddCommGroup D] [Module ℝ D] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (ι : D →ₗ[ℝ] C_c(X,ℝ)) (hi : Injective ι) (hm : ∀ y, ∃ x,0 ≤ ι x + y)
    (L : D →ₗ[ℝ] ℝ) (hp : ∀ x,0 ≤ ι x → 0 ≤ L x) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ ∀ x, L x = ∫ z, ι x z ∂μ := by
  let : PosSMulMono ℝ C_c(X,ℝ) := ⟨fun _ ha _ _ h x ↦ mul_le_mul_of_nonneg_left (h x) ha⟩
  obtain ⟨g,hg⟩ := majorizing_extension ι hi hm L hp
  exact ⟨RealRMK.rieszMeasure g,inferInstance,fun x ↦
    (hg x).symm.trans (RealRMK.integral_rieszMeasure _ _).symm⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation

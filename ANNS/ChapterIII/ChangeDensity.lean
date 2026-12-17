module

public import ANNS.ChapterIII.DensitiesPositive

/-! # ANNS III.1.6. Positivity does not depend on which dominating measure is used -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

namespace Represents

variable {S T : Test U → ℂ}

variable [SigmaFinite μ]

theorem change_measure [IsFiniteMeasure ν] (hs : Represents U μ S f) (h : μ ≪ ν) :
    Represents U ν S (ratio μ ν * f) := by
  constructor
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hk hc
    have hi := hs.loc.integrableOn_compact_subset hk hc
    rw [IntegrableOn,← Measure.withDensity_rnDeriv_eq μ ν h,restrict_withDensity hc.measurableSet,
      integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv μ ν)
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν))] at hi
    simpa only [IntegrableOn,Complex.real_smul,ratio,Pi.mul_def] using! hi
  · intro φ
    rw [hs.test,← integral_rnDeriv_smul h]
    simp only [Complex.real_smul,ratio,Pi.mul_apply,mul_assoc]

theorem nonnegative (hs : Represents U μ S f) (hp : IsPositiveMeasure U S) :
    ∀ᵐ x ∂μ.restrict U, 0 ≤ f x := by
  obtain ⟨ν,hν,hv,he⟩ := represented hp
  obtain ⟨ρ,hρ,h,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ+ν)
  have hμρ := (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl : μ ≤ μ+ν)).trans h
  have hνρ := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl : ν ≤ μ+ν)).trans h
  have heq := (hs.change_measure hμρ).unique (ratio_represents hνρ hv he)
  filter_upwards [(hμρ.restrict U).ae_le heq,ae_restrict_of_ae (Measure.rnDeriv_pos hμρ),
      ae_restrict_of_ae (hμρ.ae_le (Measure.rnDeriv_lt_top μ ρ))] with x hx h₁ h₂
  have hpos : 0 < (μ.rnDeriv ρ x).toReal := ENNReal.toReal_pos h₁.ne' h₂.ne
  have hn : ratio μ ρ x ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hi : 0 ≤ (ratio μ ρ x)⁻¹ := by
    rw [ratio,← ofReal_inv]
    exact (nonneg_iff_coeff _).mpr ⟨_,(inv_pos.mpr hpos).le,rfl⟩
  have hy : 0 ≤ ratio μ ρ x * f x := le_trans (ratio_nonneg ν ρ x) (ge_of_eq hx)
  simpa only [inv_mul_cancel_left₀ hn] using mul_nonneg hi hy

theorem positive_iff (hs : Represents U μ S f) :
    IsPositiveMeasure U S ↔ ∀ᵐ x ∂μ.restrict U, 0 ≤ f x :=
  ⟨hs.nonnegative,hs.positive⟩

end Represents

end ANNS.ChapterIII.Bidegree.MeasureCoefficients

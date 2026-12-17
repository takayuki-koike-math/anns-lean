module

public import ANNS.ChapterIII.DominatingMeasure

/-! # ANNS III.1.6. Simultaneous positive densities with respect to one finite measure -/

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

/-- The coefficient is specified only on the domain. μ may be singular with respect to volume. -/
structure Represents (U : Opens (H n)) (μ : Measure (H n)) (S : Test U → ℂ)
    (f : H n → ℂ) : Prop where
  loc : LocallyIntegrableOn f U μ
  test : ∀ φ : Test U, S φ = ∫ x, f x * φ x ∂μ

def ratio (ν μ : Measure (H n)) (x : H n) : ℂ := (ν.rnDeriv μ x).toReal

theorem ratio_nonneg (ν μ : Measure (H n)) (x : H n) : 0 ≤ ratio ν μ x :=
  nonneg_iff_coeff _ |>.mpr ⟨_,ENNReal.toReal_nonneg,rfl⟩

theorem ratio_represents [IsFiniteMeasure μ] [SigmaFinite ν] (hν : ν ≪ μ)
    (h : LocallyIntegrableOn (fun _ ↦ (1:ℂ)) U ν)
    {S : Test U → ℂ} (he : ∀ φ : Test U, S φ = ∫ x, φ x ∂ν) :
    Represents U μ S (ratio ν μ) := by
  constructor
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hk hc
    have hi := h.integrableOn_compact_subset hk hc
    rw [IntegrableOn,← Measure.withDensity_rnDeriv_eq ν μ hν,restrict_withDensity hc.measurableSet,
      integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv ν μ)
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top ν μ))] at hi
    simpa only [IntegrableOn,Complex.real_smul,mul_one] using! hi
  · intro φ
    rw [he,← integral_rnDeriv_smul hν]
    simp only [Complex.real_smul,ratio]

theorem common_densities {ι : Type} [Countable ι] {S : ι → Test U → ℂ}
    (hs : ∀ i, IsPositiveMeasure U (S i)) :
    ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∃ g : ι → H n → ℂ,
      (∀ i, Represents U μ (S i) (g i)) ∧ ∀ i x, 0 ≤ g i x := by
  choose m hm hloc htest using fun i ↦ represented (hs i)
  obtain ⟨μ,hμ,ha⟩ := common m
  exact ⟨μ,hμ,fun i ↦ ratio (m i) μ,fun i ↦ ratio_represents (ha i) (hloc i) (htest i),
    fun i ↦ ratio_nonneg (m i) μ⟩

end ANNS.ChapterIII.Bidegree.MeasureCoefficients

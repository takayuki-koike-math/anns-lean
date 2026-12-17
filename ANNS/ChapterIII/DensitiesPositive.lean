module

public import ANNS.ChapterIII.DensitiesLinear

/-! # ANNS III.1.6. Weighted tests and positivity for almost everywhere nonnegative densities -/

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

theorem multiply_test (hs : Represents U μ S f) (hg : ContDiffOn ℝ ∞ g U) :
    Represents U μ (fun φ ↦ S (weighted g hg φ)) (f*g) := by
  refine ⟨hs.loc.mul_continuousOn hg.continuousOn U.isOpen.isLocallyClosed,fun φ ↦ ?_⟩
  simp only [hs.test,weighted_apply,Pi.mul_apply,mul_assoc]

theorem positive (hs : Represents U μ S f) (hp : ∀ᵐ y ∂μ.restrict U, 0 ≤ f y) :
    IsPositiveMeasure U S := by
  let r (x : H n) := (f x).re.toNNReal
  have hr : AEMeasurable r (μ.restrict U) :=
    continuous_real_toNNReal.measurable.comp_aemeasurable
      (Complex.continuous_re.measurable.comp_aemeasurable hs.loc.aestronglyMeasurable.aemeasurable)
  have he : ∀ᵐ x ∂μ.restrict U, ((r x : ℝ) : ℂ) = f x := by
    filter_upwards [hp] with x hx
    obtain ⟨c,hc,h⟩ := (nonneg_iff_coeff _).mp hx
    simp only [r,h,ofReal_re,Real.coe_toNNReal _ hc]
  refine ⟨(μ.restrict U).withDensity (fun x ↦ r x),?_,?_⟩
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hK hc
    rw [IntegrableOn,restrict_withDensity hc.measurableSet,
      integrable_withDensity_iff_integrable_smul₀ hr.restrict,Measure.restrict_restrict_of_subset hK]
    refine (hs.loc.integrableOn_compact_subset hK hc).integrable.congr ?_
    filter_upwards [ae_mono (Measure.restrict_mono hK le_rfl) he] with x hx
    change f x = (r x : ℝ) • (1:ℂ)
    rw [Complex.real_smul,hx,mul_one]
  · intro φ
    rw [hs.test,integral_withDensity_eq_integral_smul₀ hr,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set (H n)))
        (fun x hx ↦ by rw [φ.zero_on_compl hx,Pi.zero_apply,mul_zero])]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change f x * φ x = (r x : ℝ) • φ x
    rw [Complex.real_smul,hx]

end Represents

theorem scale_positive {S : Test U → ℂ} (h : IsPositiveMeasure U S) (r : ℂ) :
    IsPositiveMeasure U ((r * conj r) • S) := by
  obtain ⟨μ,_,f,hf,hp⟩ := common_densities (S := fun _ : Unit ↦ S) (fun _ ↦ h)
  apply ((hf ()).smul (r*conj r)).positive
  filter_upwards with x
  rw [Pi.smul_apply,smul_eq_mul,Complex.mul_conj]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨normSq_nonneg _,rfl⟩) (hp () x)

end ANNS.ChapterIII.Bidegree.MeasureCoefficients

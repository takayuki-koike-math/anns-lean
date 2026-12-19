module

public import ANNS.ChapterIII.AxisDirac

/-! # ANNS III.2.101. A proper linear parametrization of a current with locally integrable weight -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

open PotentialCurrent Hypersurface OneOne Plurisubharmonic.Representation

namespace ProperParam

variable {L : H p →L[ℂ] H n} {g : H n → ℝ}

def massMeasure (L : H p →L[ℂ] H n) :=
  Measure.map L (MeasureTheory.volume : Measure (H p))

variable (h : ProperParam L ⊤ Ω) (he : MeasurableEmbedding L)
    (hg : LocallyIntegrableOn (g ∘ L) (univ : Set (H p)) MeasureTheory.volume)

include h he hg in
theorem weight_local : LocallyIntegrableOn (lift g) Ω (massMeasure L) := by
  apply Complex.ofRealCLM.locallyIntegrableOn_comp
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hi hc
  rw [massMeasure,he.integrableOn_map_iff]
  apply hg.integrableOn_compact_subset (subset_univ _)
  simpa using h.proper K hc hi

def total (h : ProperParam L ⊤ Ω) (g : H n → ℝ) : Field (Test Ω) n →ₗ[ℂ] ℂ :=
  (2:ℂ)^p • ((action (⊤ : Opens (H p))
    (regular MeasureTheory.volume ⊤ (lift (g ∘ L)) ⊗ₜ[ℂ] 1)).comp h.pullTest)

include hg in
theorem total_apply (η : Field (Test Ω) n) :
    h.total g η = h.value g η := (h.scalar_action hg η).symm

include he hg in
theorem total_simple (φ : Test Ω) (w : Alg n) :
    h.total g (φ ⊗ₜ[ℂ] w) =
      sample L w * regular (massMeasure L) Ω (lift g) φ := by
  rw [h.total_apply hg,regular_apply _ (h.weight_local he hg),value,
    show ((⊤ : Opens (H p)) : Set (H p)) = univ from rfl,setIntegral_univ,massMeasure,
    he.integral_map,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro z
  rw [L.fderiv,ev_simple,map_smul,smul_eq_mul]
  change _ = sample L w * ((g (L z) : ℂ) * φ (L z))
  ring

include he hg in
theorem total_continuous : IsCurrent (h.total g) := by
  intro w
  simp_rw [h.total_simple he hg]
  exact continuous_const.mul (regular _ _ _).continuous

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

module

public import ANNS.ChapterIII.TransportRegular
public import ANNS.ChapterIII.RestrictCoefficientCurrent

/-! # ANNS III.2.112. Local L¹ potentials, addition and invariance under a.e. change -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open Jacobian Transport

theorem regular_L1_add (hf : L1 Ω f) (hg : L1 Ω g) :
    regular MeasureTheory.volume Ω (lift (f+g)) =
      regular MeasureTheory.volume Ω (lift f) + regular MeasureTheory.volume Ω (lift g) := by
  apply ContinuousLinearMap.ext
  intro φ
  have hi : LocallyIntegrableOn (lift f) Ω MeasureTheory.volume := Complex.ofRealCLM.locallyIntegrableOn_comp hf
  have hj : LocallyIntegrableOn (lift g) Ω MeasureTheory.volume := Complex.ofRealCLM.locallyIntegrableOn_comp hg
  rw [regular_integral (hf.add hg : L1 Ω (f+g)),add_apply,regular_integral hf,
    regular_integral hg,← integral_add
      (regular_integrable MeasureTheory.volume hi φ).integrableOn
      (regular_integrable MeasureTheory.volume hj φ).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    simp only [lift,Pi.add_apply,Complex.ofReal_add,add_mul])

theorem hessian_L1_add (hf : L1 Ω f) (hg : L1 Ω g) :
    hessianCurrent Ω (f+g) = hessianCurrent Ω f + hessianCurrent Ω g := by
  rw [hessianCurrent,hessianCurrent,hessianCurrent,regular_L1_add hf hg,
    TensorProduct.add_tmul,map_add,map_add,smul_add]

theorem hessian_L1_congr (hf : L1 Ω f) (hg : L1 Ω g)
    (he : f =ᵐ[MeasureTheory.volume.restrict (Ω : Set _)] g) :
    hessianCurrent Ω f = hessianCurrent Ω g := by
  have ht : regular MeasureTheory.volume Ω (lift f) =
      regular MeasureTheory.volume Ω (lift g) := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [regular_integral hf,regular_integral hg]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [lift,lift,hz]
  rw [hessianCurrent,hessianCurrent,ht]

theorem restrict_L1 (i : U ≤ V) (hf : L1 V f) :
    restrict i (hessianCurrent V f) = hessianCurrent U f := by
  rw [hessianCurrent,hessianCurrent,map_smul,restriction_commutes,
    restriction_commutes,restrict,TensorProduct.map_tmul,LinearMap.id_apply,restrict_regular i hf]

theorem change_L1 {F G : H n → H n} (h : Biholomorphic F G U V)
    (hf : L1 V f) (hf' : L1 U (f ∘ F)) :
    pullCurrent h (hessianCurrent V f) = hessianCurrent U (f ∘ F) := by
  rw [hessianCurrent,hessianCurrent,map_smul,formula_125_currents h,
    formula_125_currents h,pull_regular h hf hf']

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

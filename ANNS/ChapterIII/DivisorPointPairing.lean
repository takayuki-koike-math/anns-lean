module

public import ANNS.ChapterIII.DivisorAttachedMetric

/-! # ANNS III.2.139–140. The pointwise formula for the metric off the support of a section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open Atlas Atlas.Potential Plurisubharmonic.PotentialCurrent
variable (hs : nondegenerate s)


theorem frame_pair (hx : x ∈ a.base) (hn : ev L x s ≠ 0) :
    (attached s h hs).form x (a.basisVector x 0) (a.basisVector x 0) =
      ((‖coeff s a x‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  have hp : 0 < ‖coeff s a x‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (mt (coeff_zero s a hx).mp hn)) _
  rw [SingularMetric.frame_sq _ a hx,weight_off s h a hs hx hn,
    Real.exp_neg,Real.exp_log hp,Complex.ofReal_inv]

theorem fiber (hx : x ∈ a.base) (hn : ev L x s ≠ 0) (ξ η : ℂ) :
    (attached s h hs).form x (ξ • a.basisVector x 0) (η • a.basisVector x 0) =
      (ξ / coeff s a x) * conj (η / coeff s a x) := by
  rw [map_smul ((attached s h hs).form x),LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,smul_eq_mul,
    frame_pair s h a hs hx hn,map_div₀,div_mul_div_comm,Complex.mul_conj',
    Complex.ofReal_pow,div_eq_mul_inv,mul_assoc]

theorem canonical_pair (hn : ev L x s ≠ 0) :
    (attached s h hs).form x (ev L x s) (ev L x s) = 1 := by
  obtain ⟨d,hd⟩ := L.data.displays_cover x
  have he := Metric.frame_span d hd (ev L x s)
  change ev L x s = coeff s d x • d.basisVector x 0 at he
  rw [he,fiber s h d hs hd hn,div_self (mt (coeff_zero s d hd).mp hn),map_one,mul_one]

theorem off_divisor (hn : ev L x s ≠ 0) (ξ η : ℂ) :
    (attached s h hs).form x (ξ • ev L x s) (η • ev L x s) = ξ * conj η := by
  rw [map_smul ((attached s h hs).form x),LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,smul_eq_mul,
    canonical_pair s h hs hn,mul_one]

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric

module

public import ANNS.ChapterIII.DivisorEquationLog
public import ANNS.ChapterIII.KodairaSectionSpace
public import ANNS.ChapterIII.SingularMetric

/-! # ANNS III.2.139–140. The norm of a section in any holomorphic frame, including its zero set -/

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


def nondegenerate : Prop := ∀ x : X,∃ᶠ y in 𝓝 x,ev L y s ≠ 0

def coeff (x : X) := evalFrame L a.frame x s
def equation := coeff s a ∘ a.e.symm

theorem coeff_zero (hx : x ∈ a.base) : coeff s a x = 0 ↔ ev L x s = 0 :=
  eval_zero_iff L a.frame (a.valid hx) s

theorem analytic_equation : AnalyticOnNhd ℂ (equation s a) a.domain :=
  fun _ hz => a.analytic hz (eval_good L a.frame s (a.valid (a.from_domain hz)))

theorem regular_equation (hs : nondegenerate s) : RegularOn a.domain (equation s a) := by
  refine ⟨analytic_equation s a,fun z hz => ?_⟩
  have hx := a.from_domain hz
  have ht : Tendsto a.e (𝓝 (a.e.symm z)) (𝓝 z) := by
    simpa only [a.e.right_inv hz.1] using (a.e.continuousAt (a.source hx)).tendsto
  by_contra he
  apply hs (a.e.symm z)
  filter_upwards [ht.eventually (not_frequently.mp he),a.base.isOpen.mem_nhds hx] with y hy hm
  apply not_not.mpr
  apply (coeff_zero s a hm).mp
  simpa only [equation,Function.comp_apply,a.e.left_inv (a.source hm),not_not] using hy

def sizeSq (x : X) : ℝ := (h.form x (ev L x s) (ev L x s)).re
def logNorm (x : X) : ℝ := Real.log (sizeSq s h x)

theorem size_formula (hx : x ∈ a.base) :
    sizeSq s h x = ‖coeff s a x‖ ^ 2 * h.lengthSq a x := by
  have he : h.form x (ev L x s) (ev L x s) = ((‖coeff s a x‖ ^ 2 * h.lengthSq a x : ℝ) : ℂ) := by
    rw [h.pair_line a hx,Complex.ofReal_mul,Complex.ofReal_pow,Complex.mul_conj']
    rfl
  rw [sizeSq,he,Complex.ofReal_re]

theorem log_formula (hx : x ∈ a.base) (hn : coeff s a x ≠ 0) :
    logNorm s h x = Real.log (‖coeff s a x‖ ^ 2) - h.weight a x := by
  rw [logNorm,size_formula s h a hx,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    (h.lengthSq_pos a hx).ne',Metric.weight,sub_neg_eq_add]

theorem log_ae (hs : nondegenerate s) :
    logNorm s h ∘ a.e.symm =ᵐ[volume.restrict (a.domain : Set _)]
      realLog (equation s a) - h.weight a ∘ a.e.symm := by
  filter_upwards [ae_restrict_mem a.domain.isOpen.measurableSet,(regular_equation s a hs).ae_ne]
    with z hz hn
  exact log_formula s h a (a.from_domain hz) hn

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric

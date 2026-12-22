module

public import ANNS.ChapterIII.DivisorUniqueMetric
public import ANNS.ChapterIII.StrictChartSmooth
public import ANNS.ChapterIII.LineMetricRatio

/-! # ANNS III.2.146. Exponential change of a smooth Hermitian metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport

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



variable {ψ : X → ℝ}
open Atlas

def adjust (h : L.data.Metric) (hs : A.RealCOn ∞ ψ univ) : L.data.Metric where
  form x := (Real.exp (-ψ x) : ℂ) • h.form x
  symm x u v := by simp only [LinearMap.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,h.symm x u v]
  pos x u hu := mul_pos (show (0:ℂ) < ↑(Real.exp (-ψ x)) by exact_mod_cast Real.exp_pos _) (h.pos x u hu)
  smooth a i j := by
    have hd : ContDiffOn ℝ ∞ (ψ ∘ a.e.symm) a.domain := by
      intro z hz
      have he := (Atlas.realC_iff a.admitted (a.e.map_target hz.1)).mp
        (hs _ (mem_univ _))
      change ContDiffAt ℝ ∞ (ψ ∘ a.e.symm) (a.e (a.e.symm z)) at he
      rw [a.e.right_inv hz.1] at he
      exact he.contDiffWithinAt
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hd.neg.exp).mul (h.smooth a i j)

theorem adjust_form (hs : A.RealCOn ∞ ψ univ) (x : X) (u v : L.V x) :
    (adjust h hs).form x u v = (Real.exp (-ψ x) : ℂ) * h.form x u v := rfl

theorem adjust_length (hs : A.RealCOn ∞ ψ univ) (x : X) :
    (adjust h hs).lengthSq a x = Real.exp (-ψ x) * h.lengthSq a x := by
  unfold Metric.lengthSq
  rw [adjust_form,Complex.re_ofReal_mul]

theorem adjust_weight (hs : A.RealCOn ∞ ψ univ) (hx : x ∈ a.base) :
    (adjust h hs).weight a x = h.weight a x + ψ x := by
  rw [Metric.weight,Metric.weight,adjust_length,Real.log_mul (Real.exp_pos _).ne'
    (h.lengthSq_pos a hx).ne',Real.log_exp]
  ring

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport
module

public import ANNSUedaBridge.CollarUpper

/-! # ANNS III.3.12. Pulling back the inverse Schröder coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


structure Bridge (η A r : ℝ) (G F J H : ℂ → ℂ) : Prop where
  data : Realizes η A G F J
  scale : ScaleRange A r
  chart : InverseChart (rot (-1/A : ℝ)) r (parent A F J) H

theorem Bridge.branch (d : Bridge η A r G F J H) (e : Upper A r w) :
    Branch A r J w := e.inverse d.scale d.data.collar

def pull (A : ℝ) (J H : ℂ → ℂ) (w : ℂ) := H (project A (invFun J w))
def gauge (A : ℝ) (J H : ℂ → ℂ) (w : ℂ) :=
  pull A J H w / (-node A * deck A w)

theorem Bridge.pull_reg (d : Bridge η A r G F J H) (e : Upper A r w) :
    AnalyticAt ℂ (pull A J H) w := by
  have b := d.branch e
  have c := (d.scale.project_reg b.high).comp b.regular
  have t := d.scale.project_norm b.high
  exact (d.chart.reg _ (mem_ball_zero_iff.mpr
    (t.trans (half_lt_self d.scale.pos)))).comp (f := project A ∘ invFun J) (x := w) c

theorem Bridge.gauge_reg (d : Bridge η A r G F J H) (e : Upper A r w) :
    AnalyticAt ℂ (gauge A J H) w := by
  have h : Differentiable ℂ (deck A) := fun z => (deck_deriv _ z).differentiableAt
  exact (d.pull_reg e).div (analyticAt_const.mul (h.analyticAt w))
    (mul_ne_zero (neg_ne_zero.mpr (node_ne d.scale.base)) (deck_ne _ _))

theorem Bridge.equation (d : Bridge η A r G F J H) (e : Upper A r w) :
    H (parent A F J (project A (invFun J w))) = rot (-1/A : ℝ)*pull A J H w := by
  apply d.chart.equation d.scale.pos
  · exact fun z hz => d.data.collar.parent_regular d.data.period
      (by linarith [d.scale.unit])
  exact d.scale.project_norm (d.branch e).high

end Renormalization
end
end ANNS.ChapterIII.Dynamics

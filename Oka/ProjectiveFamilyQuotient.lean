module

public import Oka.Jump
public import Oka.SphereFunctions

/-! Jointly analytic division by the difference of the second coordinate and a constant. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000



open Cartan

def quotient (p : ℂ) (F : ℂ × ℂ → ℂ) (w : ℂ × ℂ) :=
  slopeAt (0,1) F (w.1,p) (w.2-p)

theorem quotient_eq (p : ℂ) (F : ℂ × ℂ → ℂ) (w : ℂ × ℂ) :
    (w.2-p) * quotient p F w = F w - F (w.1,p) := by
  have e := sub_smul_dslope (fun t : ℂ => F ((w.1,p) + t • ((0,1) : ℂ × ℂ))) 0 (w.2-p)
  have h : (w.1,p) + (w.2-p) • ((0,1) : ℂ × ℂ) = w := by
    ext <;> simp
  rw [h,zero_smul,add_zero,sub_zero,smul_eq_mul] at e
  exact e

theorem quotient_analytic {p : ℂ} {F : ℂ × ℂ → ℂ} {w : ℂ × ℂ}
    (hf : AnalyticAt ℂ F w) (ht : AnalyticAt ℂ F (w.1,p)) :
    AnalyticAt ℂ (quotient p F) w := by
  have h : (w.1,p) + (w.2-p) • ((0,1) : ℂ × ℂ) = w := by ext <;> simp
  have ha := slope_hol (e := ((0,1) : ℂ × ℂ)) ht (w.2-p) (by rw [h]; exact hf)
  exact ha.comp_of_eq (f := fun z : ℂ × ℂ => ((z.1,p),z.2-p))
    ((analyticAt_fst.prod analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)) rfl

end Oka.Grauert.ProjectiveFamily

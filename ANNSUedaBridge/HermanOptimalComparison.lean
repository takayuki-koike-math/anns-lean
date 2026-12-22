module

public import ANNSUedaBridge.HermanOptimalGlobal
public import ANNSUedaBridge.BrjunoYoccoz

/-! # ANNS III.3.11. Comparison with the condition at a fixed point, Remark III.3.12. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Herman CircleKAM
variable {θ r ε : ℝ}
open ANNS.ChapterIII.SmallCycles

theorem remark_3_11_equation_255 (h : Irrational θ) (p : 0 < r) :
    LocalOnStrip θ r ↔
      Summable (fun n : ℕ => Real.log (Brjuno.denoms θ (n+2)) / Brjuno.denoms θ (n+1)) :=
  remark_3_11_local_iff h p

theorem remark_3_11_quadratic (h : Irrational θ) (p : 0 < r) :
    LocalOnStrip θ r ↔ Quadratic.Linearizable θ :=
  (remark_3_11_local_iff h p).trans (Quadratic.brjuno_yoccoz h).symm

theorem remark_3_11_all_germs (h : Irrational θ) (p : 0 < r) :
    LocalOnStrip θ r ↔ ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = rot θ → ∃ g, Linearizing f (rot θ) g :=
  (remark_3_11_local_iff h p).trans (brjuno_iff_all h)

theorem remark_3_11_width_independent {s : ℝ} (h : Irrational θ)
    (p : 0 < r) (q : 0 < s) : LocalOnStrip θ r ↔ LocalOnStrip θ s :=
  (remark_3_11_local_iff h p).trans (remark_3_11_local_iff h q).symm

end
end ANNS.ChapterIII.Dynamics

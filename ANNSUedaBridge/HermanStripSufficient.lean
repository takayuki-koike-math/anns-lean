module

public import ANNSUedaBridge.HermanStripOrder

/-! # ANNS III.3.11. Analytic conjugacy whenever all iterates remain in a fixed strip. -/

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
namespace Herman
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem Traps.real_hol (a : Traps V F r R) : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ := by
  have j : ⇑(V:CircleDeg1Lift) = fun x : ℝ => (F x).re := by
    ext x
    rw [a.axis,ofReal_re]
  rw [j]
  exact fun x _ => (a.hol.analyticAt ((strip_open _).mem_nhds (strip_axis a.outer x))).re_ofReal

theorem Traps.conjugate (a : Traps V F r R) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  obtain ⟨_,_,_,b⟩ := a.mean_limit
  exact b.linearization a.real_hol

theorem Traps.finite_order (a : Traps V F r R) {q : ℚ}
    (h : (V:CircleDeg1Lift).translationNumber = (q:ℝ)) (x : ℝ) :
    ((V:CircleDeg1Lift)^q.den) x = x + q.num := by
  obtain ⟨_,_,_,b⟩ := a.mean_limit
  exact b.rational h x

end Herman
end
end ANNS.ChapterIII.Dynamics

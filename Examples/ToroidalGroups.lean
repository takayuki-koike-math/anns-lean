import ANNS.ChapterIII.ToroidalGroups

open ANNS.ChapterIII ANNS.ChapterIII.Kazama
open Suspension Toroidal Toroidal.Multipliers ComplexGeometry.HolBundle
open scoped Topology

variable {a : ℂ} {θ : ℝ}

example (ha : 1 < ‖a‖) (h : Irrational θ) :
    (ThetaGroup (BaseCurve.windows ha) θ ↔ AsymptoticallyPositive θ) ∧
    (WildGroup (BaseCurve.windows ha) θ ↔ AsymptoticallyZero θ) :=
  remark_2_202_of_norm ha h

example (A : Windows a) (h : AsymptoticallyPositive θ)
    (L : Object (structureAtlas A θ) 1) :
    ∃ F : Factor (periods a θ), F.IsTheta ∧ Presents F (bundleClass L) :=
  (theta_for_positive A h).2 L

example (A : Windows a) (h : AsymptoticallyZero θ) :
    ∃ s : Summand (periods a θ), ¬ThetaLine (lineOf A s.factor) := by
  obtain ⟨s,hs⟩ := wild_factor A h
  exact ⟨s, fun t => hs ((theta_line_of_presentation (presentation A s.factor)).mp t)⟩

example (A : Windows a) (h : Irrational θ) :
    AllTheta a θ ↔ TT 0 θ := theta_iff_TT A h

example (A : Windows a) (F G : Factor (periods a θ)) :
    lineOf A F = lineOf A G ↔ F.Cobordant G := equal_iff A F G

example (A : Windows a) (h : Irrational θ) :
    let _ := oneTopology A (phase_norm θ) circular_star
    ThetaGroup A θ ↔ T2Space (sheafH A (phase_norm θ) starPlane 1) :=
  (theta_H1 A h).2.1

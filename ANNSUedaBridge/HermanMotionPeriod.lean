module

public import ANNSUedaBridge.HermanMotionGap

/-! # ANNS III.3.11. Coordinates and estimates available after one fixed loss of height. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
structure PeriodData (A d r : ℝ) (F J : ℂ → ℂ) : Prop extends Spacious A d r where
  control : MotionBound A d F
  chart : Welded A d (motion F A) J

theorem universal_period_data :
    ∃ M : ℝ, 0 < M ∧ ∀ {A r s : ℝ}, Room (stepFloor M) A r s →
      ∀ {V : CircleDeg1Liftˣ} {F : ℂ → ℂ}, BoundedLift V F A s →
        ∃ J, PeriodData A (s-edgeLoss M) r F J := by
  obtain ⟨M,l,b,w⟩ := universal_welding
  refine ⟨M,l,?_⟩
  intro A r s h V F a
  have u : s-edgeLoss M + edgeLoss M ≤ s := by linarith
  have c := a.uniform_motion l b u
  have e : WallReal (s-edgeLoss M) (motion F A) := by
    intro z _ t
    exact a.mirror (show |z.im| ≤ s by linarith [edgeLoss_lower M])
  obtain ⟨J,j⟩ := w A (s-edgeLoss M) _ h.period.le (by linarith [h.space.tall]) (a.edge l u) e
  exact ⟨J,h.space,c,j⟩

theorem PeriodData.inner (a : PeriodData A d r F J) (p : |z.re| < 1/16)
    (i : |z.im| < d-1) : J (z+A) = F (J z) := by
  rw [a.chart.seam z p i,motion,add_comm (J z+A),sub_add_cancel]
end Herman
end
end ANNS.ChapterIII.Dynamics

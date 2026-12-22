module

public import ANNSUedaBridge.HermanCrossingInjective

/-! # ANNS III.3.11. The analytic step from a single period chart. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}
theorem Compatible.induce (c : Compatible V B A) (a : PeriodChart V F B r)
    (s : 1 ≤ r) (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000) :
    ∃ G, Wide (c.normal.forward α) G (Int.fract α⁻¹) r := by
  obtain ⟨G,h⟩ := corridor_of_boxes s (c.boxes a s q e)
  exact ⟨G,h.wide s ((reverse_number _).trans
    (c.normal.number q.data.number q.irrational q.pos))⟩

theorem PeriodChart.induce (a : PeriodChart V F B r)
    (s : 1 ≤ r) (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000) :
    ∃ (W : CircleDeg1Liftˣ) (G : ℂ → ℂ), ForwardStep V W α ∧
      Wide W G (Int.fract α⁻¹) r := by
  obtain ⟨A,c⟩ := a.compatible s q
  obtain ⟨G,u⟩ := c.induce a s q e
  exact ⟨_,G,c.normal.forward_step _,u⟩

def HasCharts (ε : ℝ) : Prop :=
  ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α r : ℝ), 1 ≤ r →
    Quiet V F α ε (r+100) → ∃ B, PeriodChart V F B r

theorem HasCharts.induction (a : HasCharts ε) (e : ε ≤ 1/100000) : CanInduce ε := by
  intro V F α r s q
  obtain ⟨_,b⟩ := a V F α r s q
  exact b.induce s q e
end Herman
end
end ANNS.ChapterIII.Dynamics

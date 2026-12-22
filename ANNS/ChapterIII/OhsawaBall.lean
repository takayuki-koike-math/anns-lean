module

public import ANNS.ChapterIII.OhsawaMeanSquare

/-! # ANNS III.2.194. Interior bound for analytic scalar functions via III.2.82 and III.2.83. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
variable {Ω : Set (H n)} {f : H n → ℂ} {u : H n} {a : ℝ}

theorem modulus_psh (o : IsOpen Ω) (h : AnalyticOnNhd ℂ f Ω) :
    Psh Ω (Plane.ofReal (fun z => ‖f z‖ ^ 2)) := by
  let F : H n → H 1 := fun z _ => f z
  have hf : AnalyticOnNhd ℂ F Ω := fun x hx =>
    AnalyticAt.pi (f:=fun _ : Fin 1 => f) (fun _ => h x hx)
  have e : Strict.square ∘ F = fun z => ‖f z‖ ^ 2 := by
    funext z
    simp [F,Strict.square,FubiniStudy.sq]
  rw [← e]
  exact proposition_2_83 (strict_square (n:=1) univ).psh isOpen_univ o hf (mapsTo_univ _ _)

theorem mean_modulus (o : IsOpen Ω) (h : AnalyticOnNhd ℂ f Ω) (ha : 0 < a)
    (e : closedBall u a ⊆ Ω) :
    ‖f u‖ ^ 2 ≤ ((MeasureTheory.volume : Measure (H n)).real (ball 0 a))⁻¹ *
      ∫ z in ball u a, ‖f z‖ ^ 2 := by
  have d := (modulus_psh o h).ball_mean MeasureTheory.volume e (WithBot.coe_ne_bot) ha
  rw [Measure.addHaar_real_ball_center] at d
  exact d

theorem interior_estimate (o : IsOpen Ω) (h : AnalyticOnNhd ℂ f Ω)
    (ha : 0 < a) (e : closedBall u (2*a) ⊆ Ω) {y : H n} (hy : y ∈ ball u a) :
    ‖f y‖ ^ 2 ≤ ((MeasureTheory.volume : Measure (H n)).real (ball 0 a))⁻¹ *
      ∫ z in closedBall u (2*a), ‖f z‖ ^ 2 := by
  have l : closedBall y a ⊆ closedBall u (2*a) := by
    intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle x y u,mem_closedBall.mp hx,mem_ball.mp hy]
  apply (mean_modulus o h ha (l.trans e)).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Plurisubharmonic.ball_pos _ (0 : H n) ha).le)
  exact setIntegral_mono_set
    (((h.continuousOn.mono e).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _))
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (ball_subset_closedBall.trans l))

end ANNS.ChapterIII.Ohsawa

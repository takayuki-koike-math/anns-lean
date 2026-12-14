import ANNS.ChapterI.ConnectedOpenZeroCohomology
import ANNS.ChapterI.ContractibleOpenDeRham
import ANNS.ChapterI.FlatSimplyConnectedFrame

/-! Public use of the actual de Rham quotient and radial primitive. The
flat-frame APIs below work for arbitrary locally constant group transitions,
without supplying a global frame or transport-independence theorem. -/

noncomputable section
open Set TopologicalSpace
open ANNS.OpenEuclideanForms

private def unitBall : Opens (Fin 3 → ℝ) := ⟨Metric.ball 0 1,Metric.isOpen_ball⟩

private theorem zero_in_ball : (0 : Fin 3 → ℝ) ∈ unitBall := by simp [unitBall]

private theorem ball_star : StarConvex ℝ 0 (unitBall : Set (Fin 3 → ℝ)) :=
  (convex_ball (0 : Fin 3 → ℝ) 1) zero_in_ball

example (η : Space (F := ℂ) unitBall 2) (hη : d unitBall η=0) :
    d unitBall (radialPrimitive unitBall ball_star η)=η :=
  d_radialPrimitive unitBall ball_star η hη

example : Subsingleton (PositiveCohomology (F := ℂ) unitBall 1) :=
  positiveCohomology_subsingleton unitBall ball_star

example : ZeroCohomology (F := ℂ) unitBall ≃ₗ[ℂ] ℂ :=
  starZeroEquiv unitBall ball_star zero_in_ball

example (U : Opens (Fin 3 → ℝ)) [ContractibleSpace U] (p : ℕ) :
    Subsingleton (PositiveCohomology (F := ℂ) U p) := contractible_positive_cohomology U

#check ANNS.CousinData.Cocycle.flat_trivializing_gauge
#check ANNS.CousinData.Cocycle.flatHomeomorph
#check ANNS.CousinData.Cocycle.flatHomeomorph_chart
#check ANNS.CousinData.Cocycle.flatFrame_linearIndependent
#check ANNS.CousinData.Cocycle.flatFrame_span
#check ANNS.CousinData.Cocycle.flatSection_coordinates_contMDiff

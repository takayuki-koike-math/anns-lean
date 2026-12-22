module

public import ANNSUedaBridge.FormalIVGermSigns
public import ANNS.ChapterIII.RealZeroEquation

/-! # ANNS IV.2.14. Closed coordinate polydiscs are semianalytic, also in dimension zero -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K G C : Set E} {x : E} {I J : Type}

open ANNS.ChapterIII.ComplexGeometry
variable {d : ℕ} {r : ℝ}

theorem closed_ball_signs (z x : Fin d → ℂ) (hr : 0 ≤ r) :
    SignsAt (Metric.closedBall z r) x := by
  let f (i : Fin d) (y : Fin d → ℂ) := Complex.normSq (y i - z i) - r^2
  apply signs_le f
  · intro i
    have q := ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt x).sub
      (analyticAt_const (v := z i))
    exact (RealEquation.analytic_single q).sub analyticAt_const
  · apply Eventually.of_forall
    intro y
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
    exact forall_congr' fun i => by
      simp only [f,sub_nonpos,Complex.normSq_eq_norm_sq,sq_le_sq₀ (norm_nonneg _) hr]
      rfl

end Along

end ANNS.ChapterIV.SteinLimit

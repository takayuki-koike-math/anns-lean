module

public import ANNSUedaBridge.CircleBrjunoData

/-! # ANNS III.3.11. Normalization by the derivative of the current chart. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}


def normalized (F H : ℂ → ℂ) (θ : ℝ) (z : ℂ) := error F H θ z / deriv H (z+θ)

theorem Data.periodic (h : Data V F θ R) (c : Chart H r A B) (l : r+A ≤ R)
    (hz : z ∈ band r) : error F H θ (z+1) = error F H θ z := by
  rw [error,c.periodic,h.period _ (c.source l hz),add_right_comm z 1,c.periodic,
    add_sub_add_right_eq_sub]
  rfl

theorem Data.signal (h : Data V F θ R) (c : Chart H r A B)
    (l : r+A ≤ R) (w : ∀ z ∈ band r, ‖error F H θ z‖ ≤ M) :
    Signal (error F H θ) r M :=
  ⟨c.pos,h.error_hol c l,fun _ hz => h.periodic c l hz,w⟩

theorem Data.normalize (h : Data V F θ R) (c : Chart H r A B)
    (l : r+A ≤ R) (w : ∀ z ∈ band r, ‖error F H θ z‖ ≤ M) :
    Signal (normalized F H θ) r (2*M) ∧ OnAxis (normalized F H θ) := by
  refine ⟨⟨c.pos,?_,?_,?_⟩,?_⟩
  · intro z hz
    have t : AnalyticAt ℂ (fun z : ℂ => deriv H (z+θ)) z :=
      (c.analytic _ (shifted hz θ)).deriv.comp (f := fun z : ℂ => z+θ)
        (analyticAt_id.add analyticAt_const)
    exact (h.error_hol c l z hz).div t (c.nonzero (shifted hz θ))
  · intro z hz
    rw [normalized,h.periodic c l hz,add_right_comm z 1,c.dperiod]
    rfl
  · intro z hz
    rw [normalized,norm_div]
    have u := div_le_div_of_nonneg_left (norm_nonneg (error F H θ z)) (by norm_num) (c.lower (shifted hz θ))
    exact u.trans (by linarith [w z hz])
  · intro x
    rw [normalized,map_div₀,h.axis c x,← ofReal_add,c.axis_deriv]

theorem Signal.cauchy (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d)) :
    ‖deriv F z‖ ≤ M / d := by
  have u := buffer hz (show r-d+d ≤ r by linarith)
  apply norm_deriv_le_of_forall_mem_sphere_norm_le hd
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hd.ne']
    exact (h.analytic.mono u).differentiableOn
  exact fun _ hx => h.bound _ (u (sphere_subset_closedBall hx))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics

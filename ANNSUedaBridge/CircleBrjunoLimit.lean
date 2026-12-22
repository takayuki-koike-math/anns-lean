module

public import ANNSUedaBridge.CircleBrjunoConvergence

/-! # ANNS III.3.11. The limit is real, close and of degree one. -/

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

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

structure Solution (F : ℂ → ℂ) (θ t : ℝ) (i : ℕ) (K : ℕ → ℂ → ℂ) (H : ℂ → ℂ) : Prop where
  room : Room θ t i
  seq : Process F θ t i K
  uniform : TendstoUniformlyOn K H atTop (band (36*t))
  outside : ∀ z ∉ band (36*t), H z = z

theorem Solution.at_point (a : Solution F θ t i K H) (hz : z ∈ band (36*t)) :
    Tendsto (fun n => K n z) atTop (𝓝 (H z)) := a.uniform.tendsto_at hz

theorem Solution.close (a : Solution F θ t i K H) (hz : z ∈ band (36*t)) :
    ‖H z - z‖ ≤ t := by
  refine le_of_tendsto ((a.at_point hz).sub_const z).norm (Eventually.of_forall fun n => ?_)
  exact ((a.seq.genuine n).chart.near _ (narrow _ _ _ hz)).trans (sub_le_self _ (reserve_nonneg _ _))

theorem Solution.periodic (a : Solution F θ t i K H) (z : ℂ) :
    H (z+1) = H z + 1 := by
  by_cases hz : z ∈ band (36*t)
  · refine tendsto_nhds_unique (a.at_point (succ hz)) (((a.at_point hz).add_const 1).congr' ?_)
    exact Eventually.of_forall fun n => ((a.seq.genuine n).chart.periodic z).symm
  · rw [a.outside z hz,a.outside (z+1) (by simpa [band] using hz)]

theorem Solution.axis (a : Solution F θ t i K H) : OnAxis H := by
  intro x
  have t := a.at_point (real_mem (mul_nonneg (by norm_num) a.room.pos.le) x)
  exact tendsto_nhds_unique (Complex.continuous_conj.continuousAt.tendsto.comp t)
    (t.congr' (Eventually.of_forall fun n => ((a.seq.genuine n).chart.real x).symm))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics

module

public import ANNSUedaBridge.HermanCrossingGlue

/-! # ANNS III.3.11. Cauchy estimate and injectivity on the required band. -/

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
variable {u : ℝ}

theorem Corridor.tangent (a : Corridor W u r G) (s : 1 ≤ r) (h : z ∈ band r) :
    ‖deriv (motion G u) z‖ ≤ 1/50 := by
  have p := (a.signal s).cauchy (d:=1/2) (by norm_num) (z:=z)
  rw [add_sub_cancel_right,show (1/100:ℝ) / (1/2) = 1/50 by norm_num] at p
  exact p h

theorem Corridor.univalent (a : Corridor W u r G) (s : 1 ≤ r) :
    InjOn G (band r) := by
  intro z h w j e
  have t := (band_convex r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => ((a.signal s).analytic z (band_mono (by linarith) hz)).differentiableAt)
    (fun _ => a.tangent s) h j
  unfold motion at t
  rw [e,sub_sub_sub_cancel_left,add_sub_add_right_eq_sub,norm_sub_rev] at t
  apply (sub_eq_zero.mp (norm_eq_zero.mp ?_)).symm
  linarith [norm_nonneg (w-z)]

theorem Corridor.wide (a : Corridor W u r G) (s : 1 ≤ r)
    (v : (W:CircleDeg1Lift).translationNumber = α) :
    Wide W G α r :=
  ⟨by linarith,a.hol.mono (band_mono (by linarith)),a.univalent s,a.axis,v⟩
end Herman
end
end ANNS.ChapterIII.Dynamics

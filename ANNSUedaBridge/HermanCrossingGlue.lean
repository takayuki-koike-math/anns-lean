module

public import ANNSUedaBridge.HermanCrossingOverlap

/-! # ANNS III.3.11. Gluing the corrected maps on a horizontal strip. -/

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

structure Corridor (W : CircleDeg1Liftˣ) (u r : ℝ) (G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G (band (r+1/2))
  near : ∀ z ∈ band (r+1/2), ‖G z - (z + u)‖ ≤ 1/100
  axis : ∀ y : ℝ, G y = (((W:CircleDeg1Lift) y):ℂ)

theorem corridor_of_boxes (s : 1 ≤ r) (a : ∀ x, ∃ G, BoxChart W u x r G) :
    ∃ G, Corridor W u r G := by
  choose D d using a
  have i : ∀ z ∈ band (r+1/2), z ∈ box z.re r := fun z h =>
    box_in z.re ((show |z.im| ≤ r+1/2 from h).trans_lt (by linarith)) rfl
  refine ⟨fun z => D z.re z,?_,fun z h => (d z.re).near z (i z h),
    fun x => (d _).axis x (i x (real_mem (by linarith) x))⟩
  intro z h
  have p := i z h
  apply ((d z.re).hol z p).congr
  filter_upwards [(box_open z.re r).mem_nhds p] with w j
  exact (d z.re).agree (d w.re) j (box_in _ j.2 rfl)

theorem Corridor.signal (a : Corridor W u r G) (s : 1 ≤ r) :
    Signal (motion G u) (r+1/2) (1/100) := by
  refine ⟨by linarith,fun z h => (a.hol z h).sub (analyticAt_id.add analyticAt_const),?_,a.near⟩
  intro z h
  rw [motion,lift_period (by linarith) a.hol _ a.axis z h,motion]
  abel
end Herman
end
end ANNS.ChapterIII.Dynamics

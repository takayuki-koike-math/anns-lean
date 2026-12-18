module

public import ANNS.ChapterIII.KernelFubini

/-! # ANNS III.2.82. Local convolution on nested coordinate neighborhoods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

def Room (V : Set (H n)) (s : ℝ) (U : Set (H n)) : Prop :=
  ∀ x ∈ V, closedBall x s ⊆ U

theorem Room.mono (h : Room V t U) (hs : s ≤ t) : Room V s U :=
  fun _ hx ↦ (closedBall_subset_closedBall hs).trans (h _ hx)

theorem Room.subset (h : Room V s U) (hs : 0 ≤ s) : V ⊆ U :=
  fun _ hx ↦ h _ hx (mem_closedBall_self hs)

theorem room_ball (a : H n) (hr : r+s ≤ t) : Room (ball a r) s (closedBall a t) := by
  intro x hx y hy
  exact mem_closedBall.mpr ((dist_triangle y x a).trans (by
    linarith [mem_closedBall.mp hy,mem_ball.mp hx]))

theorem Room.shift (h : Room V s U) (hs : 0 ≤ s) (hx : x ∈ V)
    {v : H n} (hv : v ∈ closedBall 0 1) : x+s • v ∈ U :=
  h _ hx (shift_mem x hs le_rfl hv)

theorem contDiff_room (hr : Room V s U) (hm : MeasurableSet U)
    (hs : 0 < s) (hf : IntegrableOn f U volume) :
    ContDiffOn ℝ ∞ (smooth s f) V := by
  refine (smooth_contDiff hs ((integrable_indicator_iff hm).mpr hf).locallyIntegrable).contDiffOn.congr ?_
  exact fun x hx ↦ smooth_eqOn hs fun _ hy ↦ (indicator_of_mem (hr x hx hy) f).symm

theorem finite_shift (hu : UpperSemicontinuousOn u U) (hs : 0 ≤ s)
    (hx : closedBall x s ⊆ U) (b : ℝ) :
    finiteOnBall (fun v ↦ cut b u (x+s • v)) :=
  finite_cut_comp hu (by fun_prop) (fun _ hv ↦ hx (shift_mem x hs le_rfl hv)) b

theorem smooth_avg (hs : 0 < s) (f : H n → ℝ) (x : H n) :
    smooth s f x = avg (fun v ↦ f (x+s • v)) := smooth_ball hs f x

theorem smooth_le (hu : UpperSemicontinuousOn u U) (hs : 0 < s)
    (hx : closedBall x s ⊆ U) {b c : ℝ} (hb : b ≤ c) (h : ∀ y ∈ closedBall x s,u y ≤ c) :
    smooth s (cut b u) x ≤ c := by
  rw [smooth_avg hs]
  exact (avg_le (finite_shift hu hs.le hx b) (finite_const _ c)
    (fun v hv ↦ cut_le.mpr ⟨hb,h _ (shift_mem x hs.le le_rfl hv)⟩)).trans_eq (avg_const _ _)

end ANNS.ChapterIII.Plurisubharmonic.Mollifier

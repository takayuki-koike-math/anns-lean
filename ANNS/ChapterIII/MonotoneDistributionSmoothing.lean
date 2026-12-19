module

public import ANNS.ChapterIII.PositiveTranslatedTests

/-! # ANNS III.2.118. Positivity passes to smoothing, then the radii can decrease monotonically -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

variable {T χ} (ht : TracePositive T)

include ht in
theorem trace_smear {D : Set (H n)} (hi : D ⊆ Ω) (he : ∀ z ∈ D,χ z = 1)
    (h : Room V s D) (hs : 0 < s) : nonnegativeTrace V (regularized T χ s) := by
  intro v ψ hp
  rw [commute_integral T χ hs (trace_smooth v ψ.contDiff)
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (trace_support v ψ.contDiff)),
    smooth_integral]
  apply integral_nonneg
  intro z
  by_cases hz : ‖z‖ ≤ s
  · exact mul_nonneg (rho_nonneg hs _) (shifted_nonneg T χ hi he ht h v ψ hp hz)
  dsimp only [Pi.zero_apply]
  rw [zero_sub,rho_zero hs (by rw [norm_neg]; exact (not_le.mp hz).le),zero_mul]

abbrev disk (x : H n) (r : ℝ) : Opens (H n) := ⟨ball x r,isOpen_ball⟩

structure Patch (x : H n) (r : ℝ) (χ : Test Ω) : Prop where
  pos : 0 < r
  large : closedBall x (5*r) ⊆ Ω
  one : ∀ z ∈ closedBall x (5*r),χ z = 1

theorem patch_exists (hx : x ∈ Ω) : ∃ r : ℝ, ∃ χ : Test Ω, Patch x r χ := by
  obtain ⟨r,hr,h⟩ := small_balls (Ω.isOpen.mem_nhds hx)
  obtain ⟨χ,_,he⟩ := bump (isCompact_closedBall _ _) h
  refine ⟨r/5,complexify Ω χ,⟨?_,?_,?_⟩⟩
  · linarith
  · rwa [show 5*(r/5) = r by ring]
  intro z hz
  rw [show 5*(r/5) = r by ring] at hz
  rw [complexify_eval,he z hz,Complex.ofReal_one]

variable (a : Patch x r χ)

include ht a in
theorem weak_regularized (hs : 0 < s) (hr : s ≤ r) :
    nonnegativeTrace (disk x (4*r)) (regularized T χ s) :=
  trace_smear ht a.large a.one (room_ball _ (by linarith)) hs

include ht a in
theorem compare_radius (hy : y ∈ ball x (2*r)) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    regularized T χ s y ≤ regularized T χ t y := by
  apply le_of_tendsto_of_tendsto (two_limits T χ hs y) (two_limits T χ (hs.trans_le hst) y)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.pos)] with d hd hd'
  have hl := (regularized_continuous T χ d).locallyIntegrable (μ := MeasureTheory.volume)
  have hp := weak_regularized ht a hd (le_of_lt hd')
  have hj : closedBall y t ⊆ ball x (3*r) := nested x (by linarith) _ hy
  refine weak_radius hl (fun u hu h ↦ ?_) a.pos hs hst hj
  exact psh_smoothed_on hl hp hu isOpen_ball (nested x (r := 4*r) (by linarith))
    (Subset.refl _) (fun _ _ ↦ rfl)

end Regularization

end ANNS.ChapterIII.LocalDolbeault

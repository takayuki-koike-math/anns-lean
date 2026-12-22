module

public import ANNSUedaBridge.DynamicsRotationDisc

/-! # ANNS III.3.10. Open invariant subdiscs and compact invariant closed discs -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


open SmallCycles
variable {θ : ℝ}


variable {H : Germ} {r s : ℝ}

namespace RotationModel
variable (D : RotationModel f μ H r)
include D

theorem subdisc_open (hs : s ≤ r) : IsOpen (H.e '' ball 0 s) :=
  H.e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall hs)).trans D.chart)

theorem closed_disc_compact (hs : s ≤ r) : IsCompact (H.e '' closedBall 0 s) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (H.e.continuousOn.mono ((closedBall_subset_closedBall hs).trans D.chart))

theorem closed_disc_mem (hs : s ≤ r) (hp : 0 < s) :
    H.e '' closedBall 0 s ∈ 𝓝 (0:ℂ) :=
  mem_of_superset ((D.subdisc_open hs).mem_nhds ⟨0,mem_ball_self hp,H.fixed⟩)
    (image_mono ball_subset_closedBall)

theorem unit_ne : μ ≠ 0 := norm_ne_zero_iff.mp (D.unit.trans_ne one_ne_zero)

theorem rotate (hz : z ∈ closedBall (0:ℂ) r) :
    μ*z ∈ closedBall (0:ℂ) r := by
  rwa [mem_closedBall_zero_iff,norm_mul,D.unit,one_mul,← mem_closedBall_zero_iff]

theorem closed_bijective (hs : s ≤ r) :
    BijOn f (H.e '' closedBall 0 s) (H.e '' closedBall 0 s) := by
  have h : closedBall (0:ℂ) s ⊆ closedBall 0 r := closedBall_subset_closedBall hs
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨μ*z,?_,(D.equation _ (h hz)).symm⟩
    rwa [mem_closedBall_zero_iff,norm_mul,D.unit,one_mul,← mem_closedBall_zero_iff]
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [D.equation _ (h hz),D.equation _ (h hw)] at he
    exact congrArg H.e (mul_left_cancel₀ D.unit_ne
      (H.e.injOn (D.chart (D.rotate (h hz))) (D.chart (D.rotate (h hw))) he))
  rintro _ ⟨z,hz,rfl⟩
  have ht : μ⁻¹*z ∈ closedBall (0:ℂ) s := by
    rwa [mem_closedBall_zero_iff,norm_mul,norm_inv,D.unit,inv_one,one_mul,← mem_closedBall_zero_iff]
  exact ⟨_,⟨_,ht,rfl⟩,by rw [D.equation _ (h ht),mul_inv_cancel_left₀ D.unit_ne]⟩

end RotationModel

end
end ANNS.ChapterIII.Dynamics

module

public import ANNSUedaBridge.DynamicsInverseCoordinate

/-! # ANNS III.3.10. Rotation domains inside any prescribed neighbourhood -/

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

/-- A closed parameter disc entirely inside a single coordinate chart.
All smaller open and closed discs use the same coordinate. -/
structure RotationModel (f : ℂ → ℂ) (μ : ℂ) (H : Germ) (r : ℝ) : Prop where
  unit : ‖μ‖ = 1
  radius : 0 < r
  chart : closedBall (0:ℂ) r ⊆ H.e.source
  hol : AnalyticOnNhd ℂ f (H.e '' closedBall 0 r)
  first : H.multiplier = 1
  equation : ∀ z ∈ closedBall (0:ℂ) r, f (H.e z) = H.e (μ*z)

theorem rotation_model (ha : AnalyticAt ℂ f 0) (hu : ‖μ‖ = 1)
    (v : Linearizing f μ h) {S : Set ℂ} (hs : S ∈ 𝓝 (0:ℂ)) :
    ∃ (H : Germ) (r : ℝ), (H.e : ℂ → ℂ) = h ∧
      RotationModel f μ H r ∧ H.e '' closedBall 0 r ⊆ S := by
  obtain ⟨H,rfl⟩ := local_coordinate v
  obtain ⟨r,hr,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((v.equation.and (H.e.open_source.mem_nhds H.zero)).and
      (H.tendsto.eventually (ha.eventually_analyticAt.and hs)))
  refine ⟨H,r,rfl,⟨hu,hr,fun _ hz => (w hz).1.2,?_,v.first,fun _ hz => (w hz).1.1⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (w hz).2.1
  · rintro _ ⟨z,hz,rfl⟩
    exact (w hz).2.2

theorem siegel_disc (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = rot θ) (h : ANNS.ChapterI.Diophantine θ)
    {S : Set ℂ} (hs : S ∈ 𝓝 (0:ℂ)) :
    ∃ (H : Germ) (r : ℝ), RotationModel f (rot θ) H r ∧ H.e '' closedBall 0 r ⊆ S := by
  obtain ⟨_,v,_⟩ := theorem_3_10_ii ha hz hd h (rot_real _)
  obtain ⟨H,r,_,d⟩ := rotation_model ha (rot_norm _) v hs
  exact ⟨H,r,d⟩

namespace RotationModel
variable (D : RotationModel f μ H r)
include D

theorem norm_mul_pow (z : ℂ) (n : ℕ) : ‖μ^n*z‖ = ‖z‖ := by
  rw [norm_mul,norm_pow,D.unit,one_pow,one_mul]

theorem orbit (hz : z ∈ closedBall (0:ℂ) r) (n : ℕ) :
    f^[n] (H.e z) = H.e (μ^n*z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ',comp_apply,ih,pow_succ',mul_assoc,D.equation]
    rwa [mem_closedBall_zero_iff,D.norm_mul_pow,← mem_closedBall_zero_iff]

theorem orbit_circle (hz : z ∈ closedBall (0:ℂ) r) (n : ℕ) :
    f^[n] (H.e z) ∈ H.e '' sphere 0 ‖z‖ := by
  refine ⟨μ^n*z,?_,(D.orbit hz n).symm⟩
  rw [mem_sphere,dist_zero_right,D.norm_mul_pow]

end RotationModel

end
end ANNS.ChapterIII.Dynamics

module

public import ANNSUedaBridge.WeldingReflectionTrace
public import Mathlib.Analysis.Complex.Liouville

/-! # ANNS III.3.11. Analytic bounds in the straightening chart. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

/-- Bounded holomorphic data on a disc whose radius is proportional to
the vertical distance to the seam. -/
structure DiskControl (h F : ℂ → ℂ) (c : ℝ) : Prop where
  pos : 0 < c
  smooth : ContDiff ℝ ∞ F
  disks : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.im → ∀ w ∈ closedBall (F z) (c*z.im),
    AnalyticAt ℂ h w ∧ ‖h w‖ ≤ 2

theorem Straightens.control (a : Straightens f F L x d) (b : JordanDisk f)
    (i : Biholomorphic g h ocean (filled f)ᶜ) (v : Tendsto g (cocompact ℂ) (cocompact ℂ)) :
    ∃ c : ℝ, DiskControl h F c ∧ DiskControl (fun y => (h y)⁻¹) F c := by
  obtain ⟨c,hc,w⟩ := a.separation b
  have j := (modulus_one i v a.on_edge).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  have u := a.ball_near c (eventually_nhdsWithin_iff.mp j)
  refine ⟨c,⟨hc,a.jet,?_⟩,⟨hc,a.jet,?_⟩⟩
  · filter_upwards [u,w] with z l t p y hy
    have s := t p hy
    exact ⟨i.backward y s,(show ‖h y‖ < 2 from l hy s).le⟩
  filter_upwards [w] with z t p y hy
  have s := t p hy
  exact ⟨(i.backward _ s).inv (ocean_ne (i.invMap s)), by
    rw [norm_inv];exact (inv_lt_one_of_one_lt₀ (i.invMap s)).le.trans (by norm_num)⟩

theorem DiskControl.estimate (a : DiskControl h F c) (j : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.im →
      ‖iteratedDeriv j h (F z)‖ ≤ j.factorial * 2 / (c*z.im)^j := by
  filter_upwards [a.disks] with z hz m
  have p := mul_pos a.pos m
  have d : AnalyticOnNhd ℂ h (closedBall (F z) (c*z.im)) := fun y hy => (hz m y hy).1
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j p ⟨?_,?_⟩
    (fun y hy => (hz m y (sphere_subset_closedBall hy)).2)
  · exact d.differentiableOn.mono ball_subset_closedBall
  rw [closure_ball _ p.ne'];exact d.continuousOn

theorem DiskControl.analytic (a : DiskControl h F c) :
    ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.im → AnalyticAt ℂ h (F z) := by
  filter_upwards [a.disks] with z hz m
  exact (hz m _ (mem_closedBall_self (mul_pos a.pos m).le)).1

end Welding
end
end ANNS.ChapterIII.Dynamics

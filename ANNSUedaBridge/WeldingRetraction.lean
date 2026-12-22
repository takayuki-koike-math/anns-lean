module

public import ANNSUedaBridge.WeldingInversion

/-! # ANNS III.3.11. Radial retraction in the original disk coordinate. -/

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

def radial (z : ℂ) := z / (‖z‖:ℂ)

theorem radial_rim (b : z ≠ 0) : radial z ∈ rim := by
  change ‖z / (‖z‖:ℂ)‖ = 1
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr b)]

theorem radial_at (hx : x ∈ rim) : radial x = x := by
  rw [radial,show ‖x‖ = 1 from hx]; simp

def returnEdge (f : ℂ → ℂ) (y : ℂ) := f (radial (inverseTrace f inside y⁻¹))

theorem JordanDisk.zero_out (p : JordanDisk f) (h : f 0 = 0) : 0 ∉ edge f :=
  fun q => p.exclude q ⟨0,mem_ball_self zero_lt_one,h⟩

theorem JordanDisk.nonempty_obstacle (p : JordanDisk f) (h : f 0 = 0) : basin f ≠ univ := by
  intro e
  have w : (f 1)⁻¹ ∈ basin f := e.symm ▸ mem_univ _
  have n : f 1 ≠ 0 := fun m => p.zero_out h ⟨_,rim_one,m⟩
  apply w.resolve_left (inv_ne_zero n)
  rw [inv_inv]
  exact mem_image_of_mem _ (rim_in rim_one)

theorem JordanDisk.inv_nonzero (p : JordanDisk f) (h : f 0 = 0) (hy : y ∉ basin f) :
    inverseTrace f inside y⁻¹ ≠ 0 := by
  intro b
  have m := inverse_right p.inj (outside_basin hy).2
  rw [b,h] at m
  exact inv_ne_zero (outside_basin hy).1 m.symm

theorem JordanDisk.on_edge (p : JordanDisk f) (h : f 0 = 0) (hy : y ∉ basin f) :
    returnEdge f y ∈ edge f :=
  mem_image_of_mem f (radial_rim (p.inv_nonzero h hy))

theorem JordanDisk.return_cont (p : JordanDisk f) (h : f 0 = 0) :
    ContinuousOn (returnEdge f) (basin f)ᶜ := by
  have b : ContinuousOn Inv.inv (basin f)ᶜ :=
    continuousOn_id.inv₀ fun _ hy => (outside_basin hy).1
  have q := (inverse_cont compact_inside p.cont p.inj).comp b
    (fun _ hy => (outside_basin hy).2)
  have w : ContinuousOn (radial ∘ inverseTrace f inside ∘ Inv.inv) (basin f)ᶜ :=
    q.div (Complex.continuous_ofReal.comp_continuousOn q.norm)
      (fun _ hy => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (p.inv_nonzero h hy)))
  exact p.cont.comp w fun _ hy => rim_in (radial_rim (p.inv_nonzero h hy))

end Welding
end
end ANNS.ChapterIII.Dynamics

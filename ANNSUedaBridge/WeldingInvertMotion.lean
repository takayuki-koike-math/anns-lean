module

public import ANNSUedaBridge.WeldingRetractPlane

/-! # ANNS III.3.11. Transfer of the boundary motion through inversion. -/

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
variable {H : unitInterval × ℂ → ℂ}

def move (H : unitInterval × ℂ → ℂ) (z : unitInterval × ℂ) :=
  if z.2 = 0 then 0 else (H (z.1,z.2⁻¹))⁻¹

theorem Pushes.moved (p : Pushes f (edge f) H) (q : JordanDisk f)
    (hy : y ∈ shell f) : move H (1,y) ∈ basin f := by
  by_cases b : y = 0
  · simp only [move,b,ite_true]
    exact basin_zero f
  have c : H (1,y⁻¹) ∉ filled f := by
    by_cases t : y ∈ basin f
    · exact p.stays (t.resolve_left b) _
    exact p.exit _ (q.on_shell hy t) (hy.resolve_left b)
  simp only [move,b,ite_false]
  exact Or.inr (by rwa [inv_inv])

theorem Pushes.in_basin (p : Pushes f (edge f) H)
    (hy : y ∈ basin f) (t : unitInterval) : move H (t,y) ∈ basin f := by
  by_cases b : y = 0
  · simp only [move,b,ite_true]
    exact basin_zero f
  simp only [move,b,ite_false]
  exact Or.inr (by rw [inv_inv];exact p.stays (hy.resolve_left b) t)

theorem Pushes.move_start (p : Pushes f (edge f) H) (y : ℂ) : move H (0,y) = y := by
  by_cases b : y = 0 <;> simp [move,b,p.start]

theorem Pushes.near_zero (p : Pushes f (edge f) H) :
    ∀ᶠ y in 𝓝 (0:ℂ), ∀ t, move H (t,y) = y := by
  filter_upwards [eventually_nhdsWithin_iff.mp (inv_limit.eventually p.far)] with y w t
  by_cases b : y = 0
  · simp [move,b]
  simp only [move,b,ite_false,w b t,inv_inv]

end Welding
end
end ANNS.ChapterIII.Dynamics

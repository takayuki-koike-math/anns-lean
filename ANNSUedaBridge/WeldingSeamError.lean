module

public import ANNSUedaBridge.WeldingAxisMirror

/-! # ANNS III.3.11. Both halves of the reflected differential equation. -/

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

def upperError (h F : ℂ → ℂ) :=
  upperCut (fun z => deriv h (F z) * CR₂ F z)

def seamError (h F : ℂ → ℂ) :=
  upperError h F + axisMirror (upperError (fun y => (h y)⁻¹) F)

theorem seamError_smooth (a : ContDiffAt ℝ N (upperError h F) 0)
    (b : ContDiffAt ℝ N (upperError (fun y => (h y)⁻¹) F) 0) :
    ContDiffAt ℝ N (seamError h F) 0 :=
  a.add (axisMirror_smooth b)

theorem CR₂_congr (e : f =ᶠ[𝓝 z] g) : CR₂ f z = CR₂ g z := by
  rw [CR₂,CR₂,e.fderiv_eq]

theorem seam_pos (m : 0 < z.im) (c : DifferentiableAt ℝ F z)
    (a : DifferentiableAt ℂ h (F z)) :
    DifferentiableAt ℝ (seamReflect (h ∘ F)) z ∧
    CR₂ (seamReflect (h ∘ F)) z = seamError h F z := by
  have e : seamReflect (h ∘ F) =ᶠ[𝓝 z] h ∘ F := by
    filter_upwards [open_upper.mem_nhds (show z ∈ upperSide from m)] with w hw
    exact ite_eq_left (show 0 < w.im from hw)
  refine ⟨((a.restrictScalars ℝ).comp z c).congr_of_eventuallyEq e,?_⟩
  rw [CR₂_congr e,CR₂_post c a]
  simp [seamError,upperError,axisMirror,upperCut,m,not_lt.mpr m.le]

theorem seam_neg (m : z.im < 0) (c : DifferentiableAt ℝ F (conj z))
    (a : DifferentiableAt ℂ (fun y => (h y)⁻¹) (F (conj z))) :
    DifferentiableAt ℝ (seamReflect (h ∘ F)) z ∧
    CR₂ (seamReflect (h ∘ F)) z = seamError h F z := by
  let k := fun y => (h y)⁻¹
  have e : seamReflect (h ∘ F) =ᶠ[𝓝 z] axisMirror (k ∘ F) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds m)] with w hw
    have b : w.im < 0 := hw
    rw [seamReflect,ite_eq_right (not_lt.mpr b.le),ite_eq_left b];rfl
  have u := axisMirror_diff (f:=k ∘ F) ((a.restrictScalars ℝ).comp _ c)
  refine ⟨u.1.congr_of_eventuallyEq e,?_⟩
  rw [CR₂_congr e,u.2,CR₂_post c a]
  simp [seamError,upperError,axisMirror,upperCut,m,not_lt.mpr m.le]

end Welding
end
end ANNS.ChapterIII.Dynamics

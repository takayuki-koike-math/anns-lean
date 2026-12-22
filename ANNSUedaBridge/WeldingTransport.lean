module

public import ANNSUedaBridge.WeldingInverse

/-! # ANNS III.3.11. Transporting a rotation through a smooth welding. -/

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

def transport (k l : ℂ → ℂ) (μ : ℂ) := k ∘ rotBy μ ∘ l

theorem Diffeo.transport (p : Diffeo k l) (m : μ ∈ rim) :
    Diffeo (Welding.transport k l μ) (Welding.transport k l μ⁻¹) :=
  p.comp ((rotation_diffeo m).comp p.symm)

theorem Diffeo.conjugates (p : Diffeo k l) (μ : ℂ) :
    Conjugates μ k (Welding.transport k l μ) := by
  intro z hz
  rw [Welding.transport,comp_apply,comp_apply,p.left hz]
  rfl

theorem Diffeo.linearizes (p : Diffeo k l) (m : μ ∈ rim) :
    ∀ z ∈ rim, l (Welding.transport k l μ z) = μ*l z :=
  fun _ hz => p.left (rotation_maps m (p.back hz))

theorem Diffeo.conjugates_iff (p : Diffeo k l) (h : MapsTo f rim rim) (t : μ ∈ rim) :
    Conjugates μ k f ↔ ∀ z ∈ rim, l (f z) = μ*l z := by
  constructor
  · intro w z hz
    have q := (p.right hz)
    have a := w (l z) (p.back hz)
    rw [q] at a
    rw [a]
    exact p.left (rotation_maps t (p.back hz))
  intro w z hz
  have v := w (k z) (p.maps hz)
  rw [p.left hz] at v
  exact (p.right (h (p.maps hz))).symm.trans (congrArg k v)

end Welding
end
end ANNS.ChapterIII.Dynamics

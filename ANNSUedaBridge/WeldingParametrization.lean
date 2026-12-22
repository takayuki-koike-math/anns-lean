module

public import ANNSUedaBridge.WeldingCompactInverse

/-! # ANNS III.3.11. Matching two parametrizations of a Jordan curve. -/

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

def Immersed (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ x ∈ rim, ∃ d, d ≠ 0 ∧ HasDerivWithinAt f d U x

theorem Immersed.mono (p : Immersed f U) (h : V ⊆ U) : Immersed f V := by
  intro x hx
  obtain ⟨d,w,u⟩ := p x hx
  exact ⟨d,w,u.mono h⟩

theorem Immersed.diff (p : Immersed f rim) : DifferentiableOn ℂ f rim := by
  intro x hx
  obtain ⟨_,_,t⟩ := p _ hx
  exact t.differentiableWithinAt

def matching (f g : ℂ → ℂ) := inverseTrace g rim ∘ f

structure Pair (f g : ℂ → ℂ) : Prop where
  first : InjOn f rim
  second : InjOn g rim
  both : f '' rim = g '' rim

theorem Pair.symm (p : Pair f g) : Pair g f := ⟨p.second,p.first,p.both.symm⟩

theorem Pair.mem (p : Pair f g) (hx : x ∈ rim) : f x ∈ g '' rim :=
  p.both ▸ mem_image_of_mem _ hx

theorem Pair.maps (p : Pair f g) : MapsTo (matching f g) rim rim :=
  fun _ hx => inverse_maps p.second (p.mem hx)

theorem Pair.eq (p : Pair f g) : EqOn f (g ∘ matching f g) rim :=
  fun _ hx => (inverse_right p.second (p.mem hx)).symm

theorem Pair.left (p : Pair f g) : LeftInvOn (matching g f) (matching f g) rim := by
  intro z hz
  change inverseTrace f rim ((g ∘ matching f g) z) = z
  rw [← p.eq hz,inverse_at p.first hz]

theorem Pair.diff (p : Pair f g) (h : Immersed f rim) (w : Immersed g rim) :
    DifferentiableOn ℂ (matching f g) rim := by
  have a : DifferentiableOn ℂ (inverseTrace g rim) (g '' rim) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,b,c⟩ := w _ hx
    exact (inverse_deriv rim_compact w.diff.continuousOn p.second hx c b).differentiableWithinAt
  exact a.comp h.diff (fun _ hx => p.mem hx)

end Welding
end
end ANNS.ChapterIII.Dynamics

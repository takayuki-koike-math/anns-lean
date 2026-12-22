module

public import ANNSUedaBridge.WeldingSiegel

/-! # ANNS III.3.11. A disk embedded up to a smooth boundary. -/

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

structure JordanDisk (f : ℂ → ℂ) : Prop where
  disc : DiffContOnCl ℂ f (ball 0 1)
  inj : InjOn f inside
  loop : Loop f

def filled (f : ℂ → ℂ) := f '' inside
def edge (f : ℂ → ℂ) := f '' rim

theorem compact_inside : IsCompact inside := by rw [inside_ball]; exact isCompact_closedBall _ _

theorem JordanDisk.cont (p : JordanDisk f) : ContinuousOn f inside :=
  (p.loop.closed_disc p.disc).continuousOn

theorem JordanDisk.precompact (p : JordanDisk f) : IsCompact (filled f) :=
  compact_inside.image_of_continuousOn p.cont

theorem JordanDisk.open_domain (p : JordanDisk f) : IsOpen (domain f) :=
  p.loop.domain_open p.disc

theorem JordanDisk.close (p : JordanDisk f) : closure (domain f) = filled f := by
  apply Subset.antisymm (closure_minimal (image_mono ball_inside) p.precompact.isClosed)
  have h := p.disc.continuousOn.image_closure
  rw [closure_ball _ one_ne_zero,← inside_ball] at h
  exact h

theorem JordanDisk.exclude (p : JordanDisk f) (hx : x ∈ edge f) : x ∉ domain f := by
  rintro ⟨y,hy,e⟩
  obtain ⟨z,hz,rfl⟩ := hx
  have i := p.inj (ball_inside hy) (rim_in hz) e
  exact (mem_ball_zero_iff.mp hy).ne ((congrArg norm i).trans hz)

theorem JordanDisk.frontier (p : JordanDisk f) : frontier (domain f) = edge f := by
  rw [p.open_domain.frontier_eq,p.close]
  ext x
  refine ⟨fun ⟨h,q⟩ => ?_,fun h => ⟨image_mono rim_in h,p.exclude h⟩⟩
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨y,(show ‖y‖ ≤ 1 from hy).eq_of_not_lt
    (fun l => q ⟨y,mem_ball_zero_iff.mpr l,rfl⟩),rfl⟩

end Welding
end
end ANNS.ChapterIII.Dynamics

module

public import ANNSUedaBridge.WeldingRotationModel
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # ANNS III.3.11. Exterior uniformization, with smooth boundary parametrization. -/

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


def ocean := {z : ℂ | 1 < ‖z‖}

/-- An exterior conformal chart with a smooth embedded boundary.
The map is normalized only by sending infinity to infinity. -/
structure Exterior (f g : ℂ → ℂ) : Prop where
  open_hol : DifferentiableOn ℂ g ocean
  closed_cont : ContinuousOn g outside
  loop : Loop g
  bij : BijOn g ocean (f '' inside)ᶜ
  same : f '' rim = g '' rim
  infinity : Tendsto g (cocompact ℂ) (cocompact ℂ)

theorem Exterior.omits (p : Exterior f g) (hz : z ∈ ocean) : g z ∉ g '' rim := by
  rw [← p.same]
  exact fun h => p.bij.mapsTo hz (image_mono rim_in h)

theorem Exterior.inj (p : Exterior f g) : InjOn g outside := by
  intro x hx y hy e
  rcases (show 1 ≤ ‖x‖ from hx).eq_or_lt with a|a <;>
    rcases (show 1 ≤ ‖y‖ from hy).eq_or_lt with b|b
  · exact p.loop.inj a.symm b.symm e
  · exact (p.omits b ⟨x,a.symm,e⟩).elim
  · exact (p.omits a ⟨y,b.symm,e.symm⟩).elim
  exact p.bij.injOn a b e

theorem Exterior.surj (p : Exterior f g) : SurjOn g outside (domain f)ᶜ := by
  intro z hz
  by_cases h : z ∈ f '' inside
  · have r : z ∈ f '' rim := by
      obtain ⟨x,hx,rfl⟩ := h
      rcases (show ‖x‖ ≤ 1 from hx).eq_or_lt with a|a
      · exact ⟨x,a,rfl⟩
      exact (hz ⟨x,mem_ball_zero_iff.mpr a,rfl⟩).elim
    rw [p.same] at r
    exact image_mono (fun x hx => (show ‖x‖ = 1 from hx).ge) r
  exact image_mono (fun x hx => (show 1 < ‖x‖ from hx).le) (p.bij.surjOn h)

theorem Exterior.far (p : Exterior f g) : IsClosed (g '' {z : ℂ | 2 ≤ ‖z‖}) := by
  let S := {z : ℂ | 2 ≤ ‖z‖}
  have c : IsClosed S := isClosed_le continuous_const continuous_norm
  have b : S ⊆ outside := fun z hz => (one_le_two : (1:ℝ) ≤ 2).trans (show 2 ≤ ‖z‖ from hz)
  rw [← range_domRestrict]
  exact (isProperMap_iff_tendsto_cocompact.mpr
    ⟨(p.closed_cont.mono b).domRestrict,
      p.infinity.comp c.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩).isClosed_range

end Welding
end
end ANNS.ChapterIII.Dynamics

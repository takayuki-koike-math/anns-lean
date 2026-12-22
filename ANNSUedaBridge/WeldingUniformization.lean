module

public import ANNSUedaBridge.WeldingExterior

/-! # ANNS III.3.11. Passage from the exterior chart to a compact collar. -/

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


theorem Exterior.covers (p : Exterior f g) (hx : x ∈ rim) :
    strip g ∈ 𝓝[(domain f)ᶜ] (g x) := by
  have b : g x ∉ g '' {z : ℂ | 2 ≤ ‖z‖} := by
    rintro ⟨z,hz,e⟩
    have a : 2 ≤ ‖z‖ := hz
    have c := p.inj ((one_le_two : (1:ℝ) ≤ 2).trans a) (rim_out hx) e
    rw [c,show ‖x‖ = 1 from hx] at a
    norm_num at a
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (p.far.isOpen_compl.mem_nhds b)] with y hy m
  obtain ⟨z,hz,rfl⟩ := p.surj hy
  have q : ‖z‖ < 2 := lt_of_not_ge (fun h => m ⟨z,h,rfl⟩)
  refine ⟨z,?_,rfl⟩
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with e|e
  · exact rim_belt e.symm
  exact subset_closure (show z ∈ belt from ⟨e,q⟩)

theorem Exterior.collar (p : Exterior f g) (h : DiffContOnCl ℂ f (ball 0 1))
    (w : Loop f) : Collar f g := by
  have a : DiffContOnCl ℂ g belt :=
    ⟨p.open_hol.mono (fun _ h => h.1), p.closed_cont.mono belt_out⟩
  have m : DisjointSides f g := by
    intro x _
    exact Eventually.of_forall fun _ hz i => p.bij.mapsTo hz (image_mono ball_inside i)
  exact ⟨⟨h,a,w,p.loop,p.same,m⟩,p.inj.mono belt_out,fun _ hx => p.covers hx⟩

theorem Exterior.smoothOnly (p : Exterior f g) (h : DiffContOnCl ℂ f (ball 0 1))
    (w : Loop f) (a : RotationChart f P μ U) (r : Aperiodic μ) (v : Maximal f) :
    SmoothOnly μ (transport (matching f g) (matching g f) μ)
      (transport (matching f g) (matching g f) μ⁻¹) (matching f g) (matching g f) :=
  a.example_of_chart (p.collar h w) r v

end Welding
end
end ANNS.ChapterIII.Dynamics

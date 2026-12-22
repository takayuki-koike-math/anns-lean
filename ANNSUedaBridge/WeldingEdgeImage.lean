module

public import ANNSUedaBridge.WeldingEdgeClosure

/-! # ANNS III.3.11. Images of boundary points for a continuously extended exterior chart. -/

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

theorem out_infinite (m : Tendsto g (cocompact ℂ) (cocompact ℂ)) (e : EqOn G g ocean) :
    Tendsto G (cocompact ℂ) (cocompact ℂ) := by
  apply m.congr'
  filter_upwards [(isCompact_closedBall (0:ℂ) 1).compl_mem_cocompact] with z h
  exact (e (lt_of_not_ge fun q => h (mem_closedBall_zero_iff.mpr q))).symm

theorem boundary_maps (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (c : ContinuousOn G outside) (e : EqOn G g ocean) : MapsTo G rim (edge f) := by
  intro x hx
  have b : x ∈ closure ocean := by rw [ocean_closed];exact rim_out hx
  have w := mem_closure_iff_nhdsWithin_neBot.mp b
  have t : Tendsto G (𝓝[ocean] x) (𝓝 (G x)) := (c x (rim_out hx)).mono ocean_outside
  have v : ∀ᶠ z in 𝓝[ocean] x, G z ∈ (filled f)ᶜ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [e hz];exact q.map hz
  rw [← p.outer_edge,q.target.frontier_eq]
  refine ⟨mem_closure_of_tendsto t v,?_⟩
  intro j
  have i := (q.backward _ j).continuousAt.tendsto.comp t
  have m : (h ∘ G) =ᶠ[𝓝[ocean] x] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [comp_apply,e hz,q.left hz,id_eq]
  have a := tendsto_nhds_unique (i.congr' m) (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact (show 1 < ‖h (G x)‖ from q.invMap j).ne ((congrArg norm a).trans hx).symm

theorem boundary_eq (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : Tendsto g (cocompact ℂ) (cocompact ℂ))
    (c : ContinuousOn G outside) (e : EqOn G g ocean) : edge f = G '' rim := by
  refine Subset.antisymm ?_ (boundary_maps p q c e).image_subset
  have v : (filled f)ᶜ ⊆ G '' outside := by
    intro y hy
    exact ⟨h y,ocean_outside (q.invMap hy),(e (q.invMap hy)).trans (q.right hy)⟩
  have b := closure_minimal v (closed_image c (out_infinite m e))
  rw [p.outer_close] at b
  intro y hy
  obtain ⟨z,hz,rfl⟩ := b (p.exclude hy)
  rcases (show 1 ≤ ‖z‖ from hz).eq_or_lt with i|i
  · exact ⟨z,i.symm,rfl⟩
  rw [e i] at hy
  exact (q.map i (image_mono rim_in hy)).elim

end Welding
end
end ANNS.ChapterIII.Dynamics

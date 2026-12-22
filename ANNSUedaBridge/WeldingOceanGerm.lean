module

public import ANNSUedaBridge.WeldingBoundaryValues

/-! # ANNS III.3.11. Connected neighbourhoods in the exterior of the unit disc. -/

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

theorem ocean_germ (hx : x ∈ rim) (w : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[ocean] x, IsPreconnected V ∧ V ⊆ U ∩ ocean := by
  have i : x⁻¹ ≠ 0 := inv_ne_zero (unit_ne hx)
  have v : ContinuousAt Inv.inv x⁻¹ := continuousAt_id.inv₀ i
  have u : Inv.inv ⁻¹' U ∈ 𝓝 x⁻¹ := v.preimage_mem_nhds (by rwa [inv_inv])
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (inter_mem u (isOpen_ne.mem_nhds i))
  let T := ball x⁻¹ r ∩ ball (0:ℂ) 1
  have c : ContinuousOn Inv.inv T := by
    intro z hz
    exact (continuousAt_id.inv₀ (b hz.1).2).continuousWithinAt
  refine ⟨Inv.inv '' T,?_,((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ c,?_⟩
  · have m : ContinuousAt Inv.inv x := continuousAt_id.inv₀ (unit_ne hx)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (m.preimage_mem_nhds (ball_mem_nhds x⁻¹ hr))] with z hz ws
    exact ⟨_,⟨ws,inv_small hz⟩,inv_inv z⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(b hz.1).1,inv_large hz.2 (b hz.1).2⟩

theorem JordanDisk.stay_out (p : JordanDisk f) (h : IsPreconnected U)
    (b : Disjoint U (edge f)) (m : (U ∩ (filled f)ᶜ).Nonempty) : U ⊆ (filled f)ᶜ := by
  apply h.subset_left_of_subset_union p.precompact.isClosed.isOpen_compl p.open_domain
    (disjoint_compl_left.mono_right (image_mono ball_inside)) _ m
  intro z hz
  by_cases e : z ∈ domain f
  · exact Or.inr e
  refine Or.inl fun l => Set.disjoint_left.mp b hz ?_
  rw [← p.frontier,p.open_domain.frontier_eq,p.close]
  exact ⟨l,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics

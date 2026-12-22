module

public import ANNSUedaBridge.WeldingOceanGerm

/-! # ANNS III.3.11. One-sided limits of conformal maps. -/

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

def traceLimit (U : Set ℂ) (h : ℂ → ℂ) (x : ℂ) := limUnder (𝓝[U] x) h

theorem traceLimit_on (c : ContinuousOn h U) : EqOn (traceLimit U h) h U :=
  fun z hz => by
    have := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hz)
    exact (c z hz).tendsto.limUnder_eq

theorem traceLimit_eq (c : ContinuousAt F x) (e : F =ᶠ[𝓝[U] x] h)
    (m : x ∈ closure U) : traceLimit U h x = F x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp m
  exact ((c.tendsto.mono_left nhdsWithin_le_nhds).congr' e).limUnder_eq

theorem traceLimit_germ (c : ∀ᶠ y in 𝓝 x, ContinuousAt F y) (e : F =ᶠ[𝓝[U] x] h) :
    traceLimit U h =ᶠ[𝓝[closure U] x] F := by
  have b := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds c,
      mem_nhdsWithin_of_mem_nhds b] with y hy j i
  exact traceLimit_eq j (eventually_nhdsWithin_iff.mpr i) hy

theorem edge_image (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : x ∈ edge f) (c : ContinuousAt F x) (e : F =ᶠ[𝓝[(filled f)ᶜ] x] h) : F x ∈ rim := by
  have b : x ∈ closure (filled f)ᶜ := (show x ∈ _root_.frontier (filled f)ᶜ by
    rwa [p.outer_edge]) |>.1
  have := mem_closure_iff_nhdsWithin_neBot.mp b
  have t : Tendsto h (𝓝[(filled f)ᶜ] x) (𝓝 (F x)) :=
    (c.tendsto.mono_left nhdsWithin_le_nhds).congr' e
  have v : F x ∈ closure ocean :=
    mem_closure_of_tendsto t (by filter_upwards [self_mem_nhdsWithin] with z hz; exact q.invMap hz)
  rw [ocean_closed] at v
  change ‖F x‖ = 1
  refine ((show 1 ≤ ‖F x‖ from v).eq_of_not_lt ?_).symm
  intro j
  have u := (q.forward _ j).continuousAt.tendsto.comp t
  have l : (g ∘ h) =ᶠ[𝓝[(filled f)ᶜ] x] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact q.right hz
  have i := tendsto_nhds_unique (u.congr' l) (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact q.map j (i.symm ▸ image_mono rim_in m)

end Welding
end
end ANNS.ChapterIII.Dynamics

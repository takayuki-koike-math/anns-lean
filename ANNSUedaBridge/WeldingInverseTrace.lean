module

public import ANNSUedaBridge.WeldingInverseSide

/-! # ANNS III.3.11. The local inverse has the right boundary values. -/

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

theorem inverse_trace (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (c : ∀ᶠ z in 𝓝 x, ContinuousAt F z) (e : F =ᶠ[𝓝[(filled f)ᶜ] x] h)
    (b : Tendsto L (𝓝 y) (𝓝 x)) (aL : ∀ᶠ w in 𝓝 y, ContinuousAt L w)
    (j : ∀ᶠ w in 𝓝 y, F (L w) = w) (k : L =ᶠ[𝓝[ocean] y] g) :
    ∀ᶠ z in 𝓝[rim] y, L z ∈ edge f ∧ traceLimit (filled f)ᶜ h (L z) = z := by
  have d := b.eventually (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e))
  have v := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp k)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [d,v,b.eventually c,aL,j] with z dz vz cz az jz
  intro hz
  have m : z ∈ closure ocean := by rw [ocean_closed]; exact rim_out hz
  have := mem_closure_iff_nhdsWithin_neBot.mp m
  have l : L z ∈ closure (filled f)ᶜ := by
    apply mem_closure_of_tendsto (az.tendsto.mono_left (nhdsWithin_le_nhds (s:=ocean)))
    filter_upwards [self_mem_nhdsWithin,vz.filter_mono nhdsWithin_le_nhds] with a ha ja
    rw [ja ha]; exact q.map ha
  refine ⟨?_,(traceLimit_eq cz (eventually_nhdsWithin_iff.mpr dz) l).trans jz⟩
  rw [← p.outer_edge,q.target.frontier_eq]
  refine ⟨l,fun i => ?_⟩
  have w := q.invMap i
  rw [← dz.self_of_nhds i,jz] at w
  exact (show 1 < ‖z‖ from w).ne (show ‖z‖ = 1 from hz).symm

theorem ext_cont {n : ℕ} (c : ContDiffAt ℝ (n + 1 : ℕ) F x) :
    ∀ᶠ z in 𝓝 x, ContinuousAt F z :=
  (c.eventually (by simp)).mono fun _ h => h.continuousAt

end Welding
end
end ANNS.ChapterIII.Dynamics

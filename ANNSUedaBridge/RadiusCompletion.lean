module

public import ANNSUedaBridge.RadiusRows

/-! # ANNS III.3.11. Closure of the larger disk locus in all boundary norms. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


def strong (r : ℝ) : Set Data := {x | ∃ α t, r < t ∧ Available α t ∧ data r α = x}

def space (r : ℝ) := closure (strong r)

theorem in_space (a : Available α t) (v : r < t) : data r α ∈ space r :=
  subset_closure ⟨α,t,v,a,rfl⟩

theorem space_available (hr : 0 < r) (d : Data) (e : d ∈ space r) : Available d.1 r := by
  have u : strong r ⊆ Prod.fst ⁻¹' {α | Available α r} := by
    rintro _ ⟨α,t,v,a,rfl⟩
    exact a.shrink hr v.le
  exact closure_minimal u ((available_closed hr).preimage continuous_fst) e

theorem continuous_entry (i j : ℕ) : Continuous (fun x : Data => x.2 i j) :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 j).continuous.comp
    ((continuous_apply i).comp continuous_snd)

theorem space_coordinate (hr : 0 < r) (d : Data) (e : d ∈ space r) (i j : ℕ) :
    d.2 i j = moment d.1 r i j := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (show d ∈ closure (strong r) from e)
  have a := space_available hr d e
  have p : Tendsto (fun x : Data => x.2 i j) (𝓝[strong r] d) (𝓝 (d.2 i j)) :=
    (continuous_entry i j).continuousWithinAt
  have q : Tendsto (fun x : Data => moment x.1 r i j) (𝓝[strong r] d) (𝓝 (moment d.1 r i j)) :=
    (moment_continuous a.irrational r i j).comp continuousAt_fst |>.continuousWithinAt
  refine tendsto_nhds_unique p (q.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨α,t,v,w,rfl⟩ := hx
  exact (w.coordinate hr v i j).symm

end Stability
end
end ANNS.ChapterIII.Dynamics

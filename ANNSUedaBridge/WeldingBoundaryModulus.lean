module

public import ANNSUedaBridge.WeldingInverseExtension

/-! # ANNS III.3.11. No prior boundary correspondence is needed for convergence of the modulus. -/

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

theorem exterior_away (q : Biholomorphic g h ocean (filled f)ᶜ)
    (t : Tendsto g (cocompact ℂ) (cocompact ℂ)) (b : 1 < r) :
    IsClosed (g '' {z : ℂ | r ≤ ‖z‖}) := by
  have c : IsClosed {z : ℂ | r ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have v : ContinuousOn g {z : ℂ | r ≤ ‖z‖} :=
    q.forward.differentiableOn.continuousOn.mono fun _ h => b.trans_le h
  rw [← range_domRestrict]
  exact (isProperMap_iff_tendsto_cocompact.mpr ⟨v.domRestrict,
    t.comp c.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩).isClosed_range

theorem modulus_one (q : Biholomorphic g h ocean (filled f)ᶜ)
    (t : Tendsto g (cocompact ℂ) (cocompact ℂ)) (m : x ∈ edge f) :
    Tendsto (fun z => ‖h z‖) (𝓝[(filled f)ᶜ] x) (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hr.trans (q.invMap hz)
  intro r hr
  have s : x ∉ g '' {z : ℂ | r ≤ ‖z‖} := by
    rintro ⟨z,hz,rfl⟩
    exact q.map (hr.trans_le hz) (image_mono rim_in m)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((exterior_away q t hr).isOpen_compl.mem_nhds s)] with z hz vz
  exact lt_of_not_ge fun i => vz ⟨h z,i,q.right hz⟩

end Welding
end
end ANNS.ChapterIII.Dynamics

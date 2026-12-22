module

public import ANNSUedaBridge.AbelDerivative

/-! # ANNS III.3.16. Exact translation on a sufficiently small petal. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

/-- A petal with the exact translation coordinate, in any specified
neighbourhood. The estimate holds on all further right half-planes. -/
theorem coordinate_on_ray (p : Parabolic F k a) (hd : d ∈ directions k a)
    {U : Set ℂ} (hu : U ∈ 𝓝 (0:ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r →
      branch k d '' Half r ⊆ U ∧ Petal F (branch k d '' Half r) ∧
      ∃ Φ, Coordinate F (branch k d '' Half r) Φ := by
  obtain ⟨E,hE,h0,e⟩ := p.translation
  have w := (mem_directions p.positive).mp hd
  obtain ⟨R,hR⟩ := lifted p w hE h0 e
  obtain ⟨s,_,hs⟩ := tail_inside p.positive d hu
  obtain ⟨C,hc,hc'⟩ := derivative_error k d hE p.positive
  have he : Tendsto (E ∘ branch k d) right (𝓝 0) := by
    simpa only [h0] using hE.continuousAt.tendsto.comp (branch_limit p.positive d)
  have hp : (1:ℝ) < 1 + (k:ℝ)⁻¹ := by
    have := p.positive
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨t,_,ht⟩ := coordinate_far he hc hp hc'
  refine ⟨max R (max s t),hR.pos.trans_le (le_max_left _ _),?_⟩
  intro r hr
  rw [max_le_iff,max_le_iff] at hr
  have v := hR.shrink hr.1
  obtain ⟨u,hU⟩ := half_nonempty r
  exact ⟨hs _ hr.2.1,v.petal p w,_,v.coordinate p w (ht r hr.2.2 u hU)⟩

end Fatou
end
end ANNS.ChapterIII.Dynamics

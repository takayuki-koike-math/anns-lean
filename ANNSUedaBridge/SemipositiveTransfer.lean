module

public import ANNSUedaBridge.SemipositivePatch
public import ANNSUedaBridge.SemipositiveFrames

/-! # ANNS V.2.1. Recovering the metric with its exact old weights near the center. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
variable {φ θ : J → X → ℝ} {i j : J}

namespace Divisor
variable (D : Divisor E Z J)
def replace (φ : J → X → ℝ) (u : X → ℝ) (i : J) (x : X) :=
  if x ∈ Z then φ i x else u x + logSq (D.eqn i x)

theorem replace_off (i : J) (hn : x ∉ Z) :
    D.replace φ u i x = u x + logSq (D.eqn i x) := ite_eq_right hn

end Divisor

namespace Weights
variable (h : Weights D U φ)
include h

theorem preserved (hs : V ⊆ U) (he : EqOn u (D.psi φ) (V \ Z)) (i : J) :
    EqOn (D.replace φ u i) (φ i) (D.patch i ∩ V) := by
  intro x hx
  by_cases hz : x ∈ Z
  · exact ite_eq_left hz
  rw [D.replace_off _ hz,he ⟨hx.2,hz⟩,h.formula hx.1 (hs hx.2) hz,sub_add_cancel]

theorem global (hz : IsClosed Z) (ho : IsOpen V) (hc : Z ⊆ V) (hs : V ⊆ U)
    (he : EqOn u (D.psi φ) (V \ Z)) (hu : Potential E Zᶜ u) :
    Weights (D.complete hz) univ (join (D.replace φ u) u) := by
  apply (join_iff hz).mpr
  refine ⟨⟨?_,?_⟩,hu,fun i x _ hn => D.replace_off i hn⟩
  · intro i
    apply Potential.local_of_eq
    intro x hx
    by_cases hn : x ∈ Z
    · exact ⟨_,_,(D.op i).inter ho,⟨hx.1,hc hn⟩,
        ((h.restrict hs).potential i),h.preserved hs he i⟩
    refine ⟨D.patch i \ Z,_,D.open_diff i,⟨hx.1,hn⟩,
      (hu.mono (V := D.patch i \ Z) (fun _ hh => hh.2)).add (D.log_pair i).1,fun _ hh => D.replace_off i hh.2⟩
  intro i j x hi hj _
  by_cases hn : x ∈ Z
  · rw [h.preserved hs he i ⟨hi,hc hn⟩,h.preserved hs he j ⟨hj,hc hn⟩]
    exact h.law i j x hi hj (hs (hc hn))
  rw [D.replace_off _ hn,D.replace_off _ hn,D.relation i j x ⟨hi,hj⟩,
    logSq_mul (D.nonzero _ _ _ ⟨hi,hj⟩) (D.nz j x ⟨hj,hn⟩)]
  ring

end Weights

end
end ANNS.ChapterV.DiscWeights

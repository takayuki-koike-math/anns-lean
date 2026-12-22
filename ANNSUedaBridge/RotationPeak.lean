module

public import ANNSUedaBridge.RotationAcrossZero

/-! # ANNS V.3.6. Two descriptions of the maximum away from the zero section. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Horizontal
namespace Data
variable (S : Data) {z w a : ℂ} {p : ℂ × ℂ} {ψ : S.Surface → ℝ}

variable {φ : Option ℂ → S.Surface → ℝ}
variable (h : DiscWeights.Weights (E := ℂ × ℂ) (S.divisor.complete S.compact.isClosed) univ φ)
include h

theorem exterior_potential : Potential (ℂ × ℂ) S.centerᶜ (φ none) :=
  (h.potential none).mono fun _ hx => ⟨hx,trivial⟩

theorem profile_max (hw : w ∈ S.f.source) (hn : w ≠ 0) :
    (∃ z ∈ rect 0 0, S.regular φ (z,w) = S.profile (φ none) w + logSq w) ∧
      ∀ z ∈ rect 0 0, S.regular φ (z,w) ≤ S.profile (φ none) w + logSq w := by
  have ht : Height S 0 := by
    have h' := S.upper
    unfold Height
    constructor <;> linarith
  have hf := S.exterior_potential h
  have hg := S.alongLeaf_good hf.continuous hf.psh hw hn
  have he (z : ℂ) (hz : z ∈ rect 0 0) : S.regular φ (z,w) =
      S.alongLeaf (φ none) w z + logSq w :=
    S.regularPart_eq h (S.box_self (p := (z,w)) ⟨Horizontal.band ht ht hz.2,hw⟩) hn
  constructor
  · obtain ⟨z,hz,he'⟩ := peak_at hg.cont ht
    exact ⟨z,hz,(he z hz).trans (congrArg (· + logSq w) he')⟩
  intro z hz
  rw [he z hz]
  exact add_le_add_left (le_peak hg.cont hg.per ht (level hz)) _

end Data

end
end ANNS.ChapterIV.Suspension

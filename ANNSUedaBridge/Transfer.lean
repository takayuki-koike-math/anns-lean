module

public import ANNSUedaBridge.Adapted
public import ANNS.ChapterIII.UedaAdaptedEnds

/-! # ANNS V.4.6. The same function has the required sign and normalized transverse expression. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open UedaLevi

namespace Family

variable {F : Family A} {a : ℝ} {φ : X → ℝ}

theorem transfer_factor (h : Factors F.patches a φ) : SmoothFactor Z a φ := by
  intro z
  have hi := F.mem z
  obtain ⟨b,hb⟩ := h z z hi
  let D := ANNS.ChapterV.equation A.toCover (F.box z).index z (F.domain hi)
  refine ⟨D,b,?_⟩
  filter_upwards [hb,F.equation hi] with x hx he
  obtain ⟨hs,hc,hp,hn,hφ⟩ := hx
  refine ⟨(F.adapted_at hs).smoothAt hc,hp,hn,?_⟩
  intro h₁
  rw [hφ h₁,he]
  rfl

theorem transfer_region {Q : (E → ℝ) → Prop} (h : Region F.patches φ Q) :
    ∃ U : Set X,IsOpen U ∧ Z ⊆ U ∧ ∀ x ∈ U \ Z,∃ e : OpenPartialHomeomorph X E,
      Coordinates.At e x ∧ ContDiffAt ℝ ∞ (φ ∘ e.symm) (e x) ∧
      Q (Coordinates.test e φ x) := by
  obtain ⟨U,ho,hz,hv⟩ := h
  refine ⟨U,ho,hz,?_⟩
  intro x hx
  obtain ⟨i,hi,hh,hq⟩ := hv x hx
  exact ⟨adapted F.patches i,F.adapted_at hi,hh,hq⟩

theorem transfer_strong (h : Region F.patches φ positiveTest) :
    ∃ U : Set X,IsOpen U ∧ Z ⊆ U ∧ Strong (U \ Z) φ := by
  obtain ⟨U,ho,hz,hv⟩ := transfer_region h
  exact ⟨U,ho,hz,Coordinates.strong hv⟩

theorem transfer_negative (h : Region F.patches φ negativeTest) :
    ∃ U : Set X,IsOpen U ∧ Z ⊆ U ∧ Negative (U \ Z) φ := by
  obtain ⟨U,ho,hz,hv⟩ := transfer_region h
  exact ⟨U,ho,hz,Coordinates.negative hv⟩

end Family

end
end ANNS.ChapterV.Surface

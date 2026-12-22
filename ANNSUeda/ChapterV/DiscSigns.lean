module

public import ANNSUeda.ChapterV.SubharmonicPeak

/-! # ANNS V.4.2–3. The one-variable form for Chapter I subharmonic germs. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic
open Metric MeasureTheory
open scoped Laplacian
namespace Disc
variable {D : Set ℂ} {f g : ℂ → ℝ} {z : ℂ}

def SubGerm (Z : Set ℂ) (f : ℂ → ℝ) : Prop :=
  ∃ U : Set ℂ,IsOpen U ∧ Z ⊆ U ∧ SubharmonicOn (Plane.ofReal f) (U \ Z)

theorem subtract (ho : IsOpen D) (hf : SubharmonicOn (Plane.ofReal f) D)
    (hn : SubharmonicOn (Plane.ofReal (-g)) D) (ha : 0 < a) :
    SubharmonicOn (Plane.ofReal (penalized f g a)) D := by
  have he : Plane.ofReal (penalized f g a) =
      Plane.ofReal f + scale a ∘ Plane.ofReal (-g) := by
    funext z
    change ↑(f z - a * g z) = (↑(f z) : WithBot ℝ) + scale a ↑(-g z)
    rw [sub_eq_add_neg,← mul_neg]
    rfl
  rw [he]
  exact Slice.sum ho hf (Slice.positive ho hn ha)

end Disc

end
end ANNS.ChapterV

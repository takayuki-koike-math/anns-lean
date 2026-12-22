module

public import ANNSUedaBridge.SmoothFactor
public import ANNS.ChapterIII.UedaAdaptedChart

/-! # ANNS V.4.6. Identifying the split adapted plane with the complex product chart. -/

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

theorem split_eq : splitPlane = pair := by
  apply ContinuousLinearEquiv.ext
  funext z
  exact Prod.ext rfl rfl

namespace Family
variable (F : Family A)

theorem adapted_eq (i : Z) : adapted F.patches i = (F.box i).e := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change splitPlane (pair.symm ((F.box i).e x)) = _
    rw [split_eq,pair.apply_symm_apply]
  · intro y
    change (F.box i).e.symm (pair (splitPlane.symm y)) = _
    rw [split_eq,pair.apply_symm_apply]
  ext x
  rw [adapted_mem]
  exact Set.ext_iff.mp (F.box i).frame_domain x

theorem adapted_at {i : Z} (h : x ∈ (adapted F.patches i).source) :
    Coordinates.At (adapted F.patches i) x := by
  rw [F.adapted_eq] at *
  exact F.at_chart h

theorem w_eq (i : Z) (x : X) : F.patches.w i x = ((F.box i).e x).2 :=
  (F.box i).frame_w x

end Family

end
end ANNS.ChapterV.Surface

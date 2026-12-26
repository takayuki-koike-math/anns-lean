module

public import ANNSUedaBridge.Koike410PSameSurface
public import ANNSUedaBridge.Koike410POrder

/-! # ANNS V.4.10. First order along infinity using the original atlas -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

variable {D}

theorem first_of_reduction (t : D.Reduction) :
    letI := surface b D
    letI := manifold b D
    HasOrder (range (infinity D)) 1 := by
  have e := same_surface b t
  let Z := range (infinity D)
  have transfer : ∀ (g h : ChartedSpace E₂ (Total D))
      (a : @IsManifold ℂ _ E₂ _ _ E₂ _ I₂ ∞ (Total D) _ g)
      (d : @IsManifold ℂ _ E₂ _ _ E₂ _ I₂ ∞ (Total D) _ h),
      g = h → @HasOrder (Total D) _ h d Z 1 → @HasOrder (Total D) _ g a Z 1 := by
    rintro g _ a d rfl
    exact id
  exact transfer _ _ (manifold b D) (manifold b (normalized t)) e
    (has_order b (normalized t) (normalized_flat t))

theorem first [CompactSpace X] (g : Fundamental.Metric b)
    (hg : g.Kahler) (ht : LinearPart.Torsion L) :
    letI := surface b D
    letI := manifold b D
    HasOrder (range (infinity D)) 1 := by
  obtain ⟨t⟩ := D.reduce g hg ht
  exact first_of_reduction b t

end Ruled

end Projective

end
end ANNS.ChapterV.Affine

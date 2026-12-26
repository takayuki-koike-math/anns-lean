module

public import ANNSUedaBridge.Koike410PSectionOfOrder

/-! # ANNS V.4.10. Type one for the infinity section of the nontrivial affine line bundle -/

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

variable [CompactSpace X]

theorem finite_flat (f : FlatPrimitive.Flat D.U (slope D)) (hn : ¬ D.HasSection) :
    letI := surface b D
    letI := manifold b D
    FiniteType (range (infinity D)) 1 := by
  let := surface b D
  let := manifold b D
  exact ⟨one_pos,has_order b D f,fun k => hn (section_of_order b D f k)⟩

variable {D}

theorem finite_of_reduction (t : D.Reduction) (hn : ¬ D.HasSection) :
    letI := surface b D
    letI := manifold b D
    FiniteType (range (infinity D)) 1 := by
  let Z := range (infinity D)
  have transfer : ∀ (g h : ChartedSpace E₂ (Total D))
      (a : @IsManifold ℂ _ E₂ _ _ E₂ _ I₂ ∞ (Total D) _ g)
      (d : @IsManifold ℂ _ E₂ _ _ E₂ _ I₂ ∞ (Total D) _ h),
      g = h → @FiniteType (Total D) _ h d Z 1 → @FiniteType (Total D) _ g a Z 1 := by
    rintro g _ a d rfl
    exact id
  exact transfer _ _ (manifold b D) (manifold b (normalized t)) (same_surface b t)
    (finite_flat b (normalized t) (normalized_flat t) (fun h => hn ((normalized_section t).mp h)))

theorem type_one (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection) :
    letI := surface b D
    letI := manifold b D
    FiniteType (range (infinity D)) 1 := by
  obtain ⟨t⟩ := D.reduce g hg ht
  exact finite_of_reduction b t hn

omit [T2Space Y] [Nonempty Y] in
theorem type_one_intrinsic [ConnectedSpace X] (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection) :
    ∃ (_hne : Nonempty Y) (_ht₂ : T2Space Y),
      letI := surface b D
      letI := manifold b D
      T2Space (Total D) ∧ IsCompact (range (infinity D)) ∧ IsConnected (range (infinity D)) ∧
      Smooth (range (infinity D)) ∧ FiniteType (range (infinity D)) 1 := by
  obtain ⟨t⟩ := D.reduce g hg ht
  let := t.unit.hausdorff
  let := has_finite D
  exact ⟨‹Nonempty Y›,‹T2Space Y›,separated D,center_compact D,center_connected D,
    smooth b D,finite_of_reduction b t hn⟩

end Ruled

end Projective

end
end ANNS.ChapterV.Affine

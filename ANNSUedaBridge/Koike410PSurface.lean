module

public import ANNSUedaBridge.Koike410PCover
public import ANNSUeda.GaugeSystem

/-! # ANNS V.4.10. The section at infinity as a smooth compact curve on a complex surface -/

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

@[instance_reducible] def surface (b : A.Pure 1) (D : Presentation B J L) :
    ChartedSpace E₂ (Total D) := PlaneModel.charts (PlaneModel.cover b D)

theorem manifold :
    letI := surface b D
    IsManifold I₂ ∞ (Total D) := PlaneModel.manifold (PlaneModel.cover b D)

theorem scalar_iff {z : Total D} {f : Total D → ℂ} :
    letI := surface b D
    (atlas D).Good f z ↔ ContMDiffAt I₂ 𝓘(ℂ) ∞ f z :=
  PlaneModel.scalar (PlaneModel.cover b D)

def equation (D : Presentation B J L) (i : J) (z : Total D) : ℂ := (chart D i z).2

theorem holomorphic (i : J) :
    letI := surface b D
    ContMDiffOn I₂ 𝓘(ℂ) ∞ (equation D i) (chart D i).source := by
  let := surface b D
  exact fun _ h => ((scalar_iff b D).mp (regular_equation h)).contMDiffWithinAt

theorem smooth :
    letI := surface b D
    Smooth (range (infinity D)) := by
  let := surface b D
  rintro z ⟨x,rfl⟩
  obtain ⟨i,h⟩ := D.covers x
  have a := PlaneModel.admitted_infinity b D i x
  exact ⟨PlaneModel.atInfinity b D i x,PlaneModel.infinity_mem b h,
    PlaneModel.forward_map (PlaneModel.cover b D) a,
    PlaneModel.backward_map (PlaneModel.cover b D) a,fun _ hu => chart_zero hu.1⟩

omit [T2Space X] [T2Space Y] [Nonempty Y] in
theorem center_compact [CompactSpace X] : IsCompact (range (infinity D)) :=
  isCompact_range (continuous_infinity D)

omit [T2Space X] [T2Space Y] [Nonempty Y] in
theorem center_connected [ConnectedSpace X] : IsConnected (range (infinity D)) :=
  isConnected_range (continuous_infinity D)

end Ruled

end Projective

end
end ANNS.ChapterV.Affine

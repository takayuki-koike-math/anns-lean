module

public import ANNSUedaBridge.Koike410PRealComparison
public import ANNSUedaBridge.Theorem46

/-! # ANNS V.4.10. The same radius in the affine theorem and Ueda's surface theorem -/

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

theorem ueda_radius {r : Total D → ℝ} (h : MetricRadius D r) :
    letI := surface b D
    letI := manifold b D
    ANNS.ChapterV.MetricRadius (range (infinity D)) r := by
  let := surface b D
  let := manifold b D
  let Z := range (infinity D)
  have eqAt : ∀ p : Z, ∃ E : ANNS.ChapterV.Equation Z p, ∃ F : Total D → ℝ,
      ∀ᶠ z in 𝓝 p.val, ANNS.ChapterV.SmoothAt F z ∧ 0 < F z ∧ r z = F z * radial E z := by
    rintro ⟨z,x,rfl⟩
    obtain ⟨i,hi⟩ := D.covers x
    obtain ⟨W,ho,hx,_,F,hF,he⟩ := h.localFrame i x hi
    let p : Z := ⟨infinity D x,mem_range_self _⟩
    let E := ANNS.ChapterV.equation (definingCover b D) i p ((infinity_source _).mpr hi)
    refine ⟨E,F,?_⟩
    filter_upwards [ho.mem_nhds hx] with z hz
    refine ⟨(PlaneModel.real_iff (PlaneModel.cover b D)).mp (hF z hz),(he z hz).1,?_⟩
    exact (he z hz).2.trans (mul_comm _ _)
  refine ⟨fun p => ⟨(eqAt p).choose⟩,?_⟩
  intro p E
  obtain ⟨G,F,hF⟩ := eqAt p
  obtain ⟨u,hu⟩ := equation_unit G E
  refine ⟨fun z => F z * ‖u z‖,?_⟩
  filter_upwards [hF,hu] with z hf hz
  refine ⟨hf.1.mul (norm_smooth hz.1 hz.2.1),mul_pos hf.2.1 (norm_pos_iff.mpr hz.2.1),?_⟩
  rw [hf.2.2,radial,hz.2.2,norm_mul,← mul_assoc]
  rfl

theorem canonical_radius {t : D.Reduction} (P : Gauge t.unit) :
    letI := surface b D
    letI := manifold b D
    Radius (range (infinity D)) (radius P) := by
  let := surface b D
  let := manifold b D
  exact (ueda_radius b D (metric_radius P)).radius

end Ruled

end Projective

end
end ANNS.ChapterV.Affine

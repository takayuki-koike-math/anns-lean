module

public import ANNSUedaBridge.Koike410PSurface

/-! # ANNS V.4.10. Generation of the full ideal of the infinity section -/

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

theorem generates (i : J) (z : Total D)
    (hz : z ∈ range (infinity D) ∩ (chart D i).source) :
    letI := surface b D
    letI := manifold b D
    Ideal.span {(Main.scalarPointGerm (chart D i).source (chart D i).open_source
      (equation D i) (holomorphic b D i) z hz.2)} =
      centerStalkIdeal I₂ (range (infinity D)) z := by
  let := surface b D
  let := manifold b D
  let U := (chart D i).source
  have ho := (chart D i).open_source
  have h := holomorphic b D i
  have hk : ∀ q ∈ U, equation D i q = 0 ↔ q ∈ range (infinity D) :=
    fun _ hq => (chart_zero hq).symm
  obtain ⟨⟨x,rfl⟩,hu⟩ := hz
  have hx := (infinity_source _).mp hu
  let p := infinity D x
  let e := PlaneModel.atInfinity b D i x
  have he : p ∈ e.source := PlaneModel.infinity_mem b hx
  have ha := PlaneModel.admitted_infinity b D i x
  have hi : ContMDiffOn I₂ I₂ ∞ e.symm e.target :=
    PlaneModel.backward_map (PlaneModel.cover b D) ha
  refine Ueda.Oka.generates_of_transverse_derivative_of_principal _ _ ho _ h
    (fun q hq => (hk q hq.2).mpr hq.1) p (mem_range_self _) hu ?_
    (Ueda.Oka.stalk_principal_of_hypersurface _ _ (mem_range_self _) _ ho hu _ h hk)
    e he hi ?_
  · exact ⟨U,ho,hu,1,fun _ => equation D i,fun _ => h,
      fun q hq => by simpa using (hk q hq).symm⟩
  have c : ContinuousAt (fun v : ℂ => ((e p).1,v)) (e p).2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hv : (fun v => equation D i (e.symm ((e p).1,v))) =ᶠ[𝓝 (e p).2] id := by
    filter_upwards [c.preimage_mem_nhds (e.open_target.mem_nhds (e.map_source he))]
      with v htv using congrArg Prod.snd (e.right_inv htv)
  rw [hv.deriv_eq,(hasDerivAt_id _).deriv]
  exact one_ne_zero

def domains (D : Presentation B J L) : Set (Total D) :=
  ⋃ i, (chart D i).source

def definingCover :
    letI := surface b D
    letI := manifold b D
    ANNS.ChapterIV.SmoothCurve.Cover (range (infinity D)) J (domains D) := by
  letI := surface b D
  letI := manifold b D
  exact {
    ambient_isOpen := isOpen_iUnion fun i => (chart D i).open_source
    domain := fun i => (chart D i).source
    isOpen := fun i => (chart D i).open_source
    subordinate := fun i => subset_iUnion (fun k => (chart D k).source) i
    covers := by
      rintro z ⟨x,rfl⟩
      obtain ⟨i,hi⟩ := D.covers x
      exact mem_iUnion.mpr ⟨i,(infinity_source _).mpr hi⟩
    coord := equation D
    holomorphic := holomorphic b D
    zero_iff := fun _ _ h => (chart_zero h).symm
    generates := generates b D }

end Ruled

end Projective

end
end ANNS.ChapterV.Affine

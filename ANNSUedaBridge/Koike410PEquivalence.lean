module

public import ANNSUedaBridge.Koike410PFlatFrame

/-! # ANNS V.4.10. A change to flat frames preserves the complex structure of the completion -/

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

variable [T2Space X] [T2Space Y] [Nonempty Y]

theorem regular_from_equation {z : Total D} {R : Atlas (Total D)}
    (h : z ∈ (chart D i).source) (p : R.RegularAt A (base D) z)
    (g : R.Good (fun u => (chart D i u).2) z) :
    R.RegularAt (atlas D) id z := by
  have u : R.RegularAt (A.prod line) (chart D i) z := by
    apply (p.pair (line_iff.mpr g)).congr
    filter_upwards [(chart D i).open_source.mem_nhds h] with v hv
    exact Prod.ext (chart_base hv).symm rfl
  have e := (target_iff _).mp ((chart D i).map_source h)
  apply ((regular_param e).comp u).congr
  filter_upwards [(chart D i).open_source.mem_nhds h] with v hv using param_chart hv

theorem regular_from_affine {z : Total D} {R : Atlas (Total D)}
    (h : z ∈ range (embed D)) (g : R.RegularAt B (finite D) z) :
    R.RegularAt (atlas D) id z := by
  rw [← finite_source] at h
  apply ((affine_regular D _).comp g).congr
  filter_upwards [(finite D).open_source.mem_nhds h] with y hy using embed_finite hy

variable (t : D.Reduction)

theorem regular_normalized : (atlas D).Regular (atlas (normalized t)) id := by
  intro z
  rcases dichotomy D z with h | e
  · exact regular_from_affine (D := normalized t) h (regular_finite (D := D) h)
  let a := base D z
  obtain ⟨i,hi⟩ := D.covers a
  have h : z ∈ (chart (normalized t) (i,a)).source := by
    have g := (infinity_source (D := normalized t) (i := (i,a)) a).mpr ⟨hi,t.mem _⟩
    rwa [normalized_infinity,show infinity D a = z from e] at g
  have hb := (normalized_domain.mp h).1
  have hc := scale_good (show a ∈ t.unit.U (i,a) from ⟨hi,t.mem _⟩)
  have hd := scale_ne (show a ∈ t.unit.U (i,a) from ⟨hi,t.mem _⟩)
  apply regular_from_equation h (regular_base D _)
  apply (((good_inv hc hd).comp (F := base D) (regular_base D z)).smul
    (regular_equation hb)).congr
  filter_upwards [(chart (normalized t) (i,a)).open_source.mem_nhds h] with p hp
  exact (normalized_coord hp).symm

theorem regular_original : (atlas (normalized t)).Regular (atlas D) id := by
  intro z
  rcases dichotomy D z with h | e
  · exact regular_from_affine (D := D) h (regular_finite (D := normalized t) h)
  let a := base D z
  obtain ⟨i,hi⟩ := D.covers a
  have h : z ∈ (chart (normalized t) (i,a)).source := by
    have g := (infinity_source (D := normalized t) (i := (i,a)) a).mpr ⟨hi,t.mem _⟩
    rwa [normalized_infinity,show infinity D a = z from e] at g
  have hc := scale_good (show a ∈ t.unit.U (i,a) from ⟨hi,t.mem _⟩)
  apply regular_from_equation (normalized_domain.mp h).1 (regular_base (normalized t) _)
  apply ((hc.comp (F := base D) (regular_base (normalized t) z)).smul (regular_equation h)).congr
  filter_upwards [(chart (normalized t) (i,a)).open_source.mem_nhds h] with p hp
  have hu : base D p ∈ t.unit.U (i,a) := (source_iff _).mp hp |>.1
  change scale t i a (base D p) * (chart (normalized t) (i,a) p).2 = _
  rw [normalized_coord hp,← mul_assoc,mul_inv_cancel₀ (scale_ne hu),one_mul]

end Projective

end
end ANNS.ChapterV.Affine

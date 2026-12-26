module

public import ANNSUedaBridge.Koike410PSmoothTheorem

/-! # ANNS V.4.10. Changing the presentation to actual flat unitary frames -/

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

def normalized (t : D.Reduction) : Presentation B (J × X) L where
  π := D.π
  reg := D.reg
  U := t.unit.U
  cover := t.unit.cover
  d i := t.d i.2
  within _ _ h := h.2
  w := t.unit.w
  put i p := t.unit.put i p.1 p.2
  proj _ _ _ h := t.unit.proj h _
  coord _ _ _ h := t.unit.coord h _
  recover _ _ h := t.unit.recover h
  good := t.unit.good
  inv := t.unit.inv
  a := t.unit.a
  change := t.unit.change

theorem normalized_flat (t : D.Reduction) :
    Flat (normalized t).U (slope (normalized t)) := t.unit.flat

theorem normalized_section (t : D.Reduction) :
    (normalized t).HasSection ↔ D.HasSection := Iff.rfl

theorem normalized_base (t : D.Reduction) (z : Total D) :
    base (normalized t) z = base D z := rfl

theorem normalized_embed (t : D.Reduction) (y : Y) :
    embed (normalized t) y = embed D y := rfl

theorem normalized_infinity (t : D.Reduction) (x : X) :
    infinity (normalized t) x = infinity D x := rfl

theorem normalized_read (t : D.Reduction) (i : J) (a : X) (y : Y) :
    (normalized t).w (i,a) y = scale t i a (D.π y) * D.w i y := rfl

variable [T2Space X] [T2Space Y]

theorem normalized_domain {t : D.Reduction} {a : X} {z : Total D} :
    z ∈ (chart (normalized t) (i,a)).source ↔
      z ∈ (chart D i).source ∧ base D z ∈ (t.d a).base := by
  rcases dichotomy D z with ⟨y,rfl⟩|h
  · change embed (normalized t) y ∈ _ ↔ _
    rw [embed_source,embed_source,normalized_read]
    change ((D.π y ∈ D.U i ∧ D.π y ∈ (t.d a).base) ∧ _ ≠ 0) ↔
      (D.π y ∈ D.U i ∧ D.w i y ≠ 0) ∧ D.π y ∈ (t.d a).base
    exact ⟨fun h => ⟨⟨h.1.1,right_ne_zero_of_mul h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,mul_ne_zero (scale_ne ⟨h.1.1,h.2⟩) h.1.2⟩⟩
  generalize base D z = u at h
  subst z
  change infinity (normalized t) u ∈ _ ↔ _
  rw [infinity_source,infinity_source]
  rfl

theorem normalized_coord {t : D.Reduction} {a : X} {z : Total D}
    (h : z ∈ (chart (normalized t) (i,a)).source) :
    (chart (normalized t) (i,a) z).2 = (scale t i a (base D z))⁻¹ * (chart D i z).2 := by
  have b := (normalized_domain.mp h).1
  rcases dichotomy D z with ⟨y,rfl⟩|e
  · change embed (normalized t) y ∈ _ at h
    obtain ⟨hi,hw⟩ := (embed_source _).mp h
    obtain ⟨hj,hv⟩ := (embed_source _).mp b
    rw [← normalized_embed t y,chart_embed hi hw,normalized_read,normalized_embed,chart_embed hj hv]
    exact mul_inv _ _
  generalize base D z = u at e
  subst z
  change infinity (normalized t) u ∈ _ at h
  rw [← normalized_infinity t u,chart_infinity ((infinity_source _).mp h),
    normalized_infinity,chart_infinity ((infinity_source _).mp b)]
  exact (mul_zero _).symm

end Projective

end
end ANNS.ChapterV.Affine

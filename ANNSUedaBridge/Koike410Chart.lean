module

public import ANNSUedaBridge.AffineTheorem

/-! # ANNS V.4.10. The defining coordinate at infinity and the norm of the divisor section -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y C : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L} {e : Y → C} {r : C → ℝ}
open Plurisubharmonic AnalyticGeometry

/-- Local description of the section at infinity and its divisor norm.
Here h is the parametrization in v = 1/w and g is the local frame norm.
Only continuity at the zero section and positivity of the frame norm there are used. -/
structure InfinityCharts (D : Presentation B J L) (e : Y → C) (r : C → ℝ) : Prop where
  chart : ∀ i : J, ∀ x ∈ D.U i,
    ∃ (h : X × ℂ → C) (g : X × ℂ → ℝ),
      ContinuousAt h (x,0) ∧ h (x,0) ∉ range e ∧
      ContinuousAt g (x,0) ∧ 0 < g (x,0) ∧
      ∀ᶠ p in 𝓝 (x,(0 : ℂ)), r (h p) = ‖p.2‖ * g p ∧
        (p.1 ∈ D.U i → p.2 ≠ 0 → h p = e (D.put i (p.1,p.2⁻¹)))

/-- Order 1/r on a common punctured neighborhood, as in ANNS p.726. -/
def ReciprocalOrder (e : Y → C) (r : C → ℝ) (f : Y → ℝ) : Prop :=
  ∃ U : Set C, IsOpen U ∧ (range e)ᶜ ⊆ U ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ y, e y ∈ U →
      0 < r (e y) ∧ a * (r (e y))⁻¹ ≤ f y ∧ f y ≤ b * (r (e y))⁻¹

/-- Uniform little-o along the section, with the absolute value. -/
def LittleOAtInfinity (e : Y → C) (r : C → ℝ) (u : Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set C, IsOpen U ∧ (range e)ᶜ ⊆ U ∧
    ∀ y, e y ∈ U → |u y| * r (e y) ≤ ε

namespace InfinityCharts
variable (h : InfinityCharts D e r)
include h

/-- The lower bound is chosen before the open neighborhood V.
This order of quantifiers is needed when V depends on an error tolerance. -/
theorem estimates {x : X} {i : J} (hx : x ∈ D.U i) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ V : Set C, IsOpen V → (range e)ᶜ ⊆ V →
        ∃ W ∈ 𝓝 x, ∃ R : ℝ, 0 < R ∧ ∀ y, D.π y ∈ W → R ≤ ‖D.w i y‖ →
          e y ∈ V ∧ a ≤ r (e y) * ‖D.w i y‖ ∧ r (e y) * ‖D.w i y‖ ≤ b := by
  obtain ⟨H,g,hH,hz,hg,hp,hl⟩ := h.chart i x hx
  let a := g (x,0) / 2
  let b := g (x,0) + 1
  have ha : 0 < a := half_pos hp
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a,b,ha,hb,?_⟩
  intro V ho hv
  have m : ∀ᶠ p in 𝓝 (x,(0 : ℂ)), H p ∈ V ∧ p.1 ∈ D.U i ∧ a < g p ∧ g p < b ∧
      r (H p) = ‖p.2‖ * g p ∧
      (p.1 ∈ D.U i → p.2 ≠ 0 → H p = e (D.put i (p.1,p.2⁻¹))) := by
    exact (hH.eventually (ho.mem_nhds (hv hz))).and
      ((continuous_fst.continuousAt.eventually ((D.U i).isOpen.mem_nhds hx)).and
        ((hg.eventually (Ioi_mem_nhds (half_lt_self hp))).and
          ((hg.eventually (Iio_mem_nhds (lt_add_one _))).and hl)))
  obtain ⟨W,hW,T,hT,hWT⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨W,hW,δ⁻¹ + 1,by positivity,?_⟩
  intro y hy hR
  let w := D.w i y
  have hi : δ⁻¹ < ‖w‖ := (lt_add_one _).trans_le hR
  have h₀ : 0 < ‖w‖ := (inv_pos.mpr hδ).trans hi
  have hw : w ≠ 0 := norm_pos_iff.mp h₀
  have ht : w⁻¹ ∈ T := by
    apply hδT
    rw [Metric.mem_ball,dist_zero_right,norm_inv]
    exact (inv_lt_comm₀ h₀ hδ).mpr hi
  obtain ⟨he,hu,h₁,h₂,h₃,h₄⟩ := hWT (show (D.π y,w⁻¹) ∈ W ×ˢ T from ⟨hy,ht⟩)
  have eq : H (D.π y,w⁻¹) = e y := by
    rw [h₄ hu (inv_ne_zero hw)]
    change e (D.put i (D.π y,(w⁻¹)⁻¹)) = _
    rw [inv_inv]
    exact congrArg e (D.recover i y hu)
  have er : r (e y) * ‖w‖ = g (D.π y,w⁻¹) := by
    rw [← eq,h₃]
    change ‖w⁻¹‖ * g (D.π y,w⁻¹) * ‖w‖ = _
    rw [norm_inv,mul_right_comm,inv_mul_cancel₀ h₀.ne',one_mul]
  rw [eq] at he
  exact ⟨he,h₁.le.trans_eq er.symm,er.trans_le h₂.le⟩

end InfinityCharts

end
end ANNS.ChapterV.Affine

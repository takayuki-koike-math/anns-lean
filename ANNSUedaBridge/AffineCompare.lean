module

public import ANNSUedaBridge.AffineReduction
public import ANNSUedaBridge.AffineInfinity

/-! # ANNS V.4.10. Local two-sided comparison for a holomorphic change of frame. -/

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
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open LinearPart
variable {L : HolBundle.Object A 1} {i j : J} {x : X} {y : Y}

namespace Presentation
variable {D : Presentation B J L}

/-- An upper little-o condition measured in the given affine coordinates. -/
def BelowFirst (D : Presentation B J L) (u : Y → WithBot ℝ) : Prop :=
  ∀ x : X, ∃ i, x ∈ D.U i ∧ ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 x, ∃ R : ℝ,
    ∀ y, D.π y ∈ W → R ≤ ‖D.w i y‖ → u y ≤ ↑(ε * ‖D.w i y‖)

namespace Reduction
variable (t : D.Reduction)

theorem estimates (h : x ∈ D.U i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ W ∈ 𝓝 x, W ⊆ (t.unit.U (i,x) : Set X) ∧
      ∀ y, D.π y ∈ W → ‖t.unit.w (i,x) y‖ ≤ C * ‖D.w i y‖ ∧
        ‖D.w i y‖ ≤ C * ‖t.unit.w (i,x) y‖ := by
  let a := coeff (L := L) (t.d x) (D.d i)
  let b := coeff (L := L) (D.d i) (t.d x)
  let C := max ‖a x‖ ‖b x‖ + 1
  have ca : ContinuousAt a x :=
    ((t.d x).coefficient_good (D.d i) 0 0 (t.mem x) (D.within i h)).continuousAt
  have cb : ContinuousAt b x :=
    ((D.d i).coefficient_good (t.d x) 0 0 (D.within i h) (t.mem x)).continuousAt
  have ha := ca.norm.eventually (Iio_mem_nhds (show ‖a x‖ < C from
    lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one))
  have hb := cb.norm.eventually (Iio_mem_nhds (show ‖b x‖ < C from
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one))
  refine ⟨C,le_add_of_nonneg_left (le_max_of_le_left (norm_nonneg _)),
    (t.unit.U (i,x) : Set X) ∩ ({z | ‖a z‖ < C} ∩ {z | ‖b z‖ < C}),
    inter_mem ((t.unit.U _).isOpen.mem_nhds ⟨h,t.mem x⟩) (inter_mem ha hb),
    inter_subset_left,?_⟩
  rintro y ⟨hy,hy₁,hy₂⟩
  constructor
  · rw [t.read,norm_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hy₁) (norm_nonneg _)
  · rw [t.write hy,norm_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hy₂) (norm_nonneg _)

theorem below {u : Y → WithBot ℝ} (hu : D.BelowFirst u) : Affine.BelowFirst t.unit u := by
  intro x
  obtain ⟨i,hi,h⟩ := hu x
  obtain ⟨C,hC,W,hW,_,hw⟩ := t.estimates hi
  have cp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨(i,x),⟨hi,t.mem x⟩,?_⟩
  intro ε hε
  obtain ⟨V,hV,R,hR⟩ := h _ (div_pos hε cp)
  refine ⟨V ∩ W,inter_mem hV hW,C*R,?_⟩
  rintro y ⟨hv,hy⟩ hr
  obtain ⟨a,b⟩ := hw y hy
  refine (hR _ hv (le_of_mul_le_mul_left (hr.trans a) cp)).trans
    (WithBot.coe_le_coe.mpr ?_)
  exact (mul_le_mul_of_nonneg_left b (div_pos hε cp).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ cp.ne'])

end Reduction
end Presentation

end
end ANNS.ChapterV.Affine

module

public import ANNS.ChapterI.TorusInterior

/-! # I.8.11. Smooth charts for the attaching faces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

abbrev Pairs := circle × circle

def coords (p : Pairs) : Space := (chartProduct p).val
def peak (x : circle) : ℝ := 2+x.val.2

theorem coords_height (p : Pairs) : (coords p).1 = peak p.2 * p.1.val.2 := rfl

theorem peak_bounds (x : circle) : 1 ≤ peak x ∧ peak x ≤ 3 := by
  obtain ⟨h,g⟩ := bounds x.property
  unfold peak
  constructor <;> linarith

theorem coords_embedding : IsEmbedding coords :=
  IsEmbedding.subtypeVal.comp chartProduct.isEmbedding

theorem coords_surj (x : Space) (h : x ∈ torus) : ∃ p,coords p = x :=
  ⟨chartProduct.symm ⟨x,h⟩,congrArg (fun y : torus ↦ y.val) (chartProduct.apply_symm_apply _)⟩

def rev (x : circle) : circle := ⟨-x.val,antipodal x.property⟩

theorem continuous_rev : Continuous rev := continuous_subtypeVal.neg.subtype_mk _

theorem rev_rev (x : circle) : rev (rev x) = x := Subtype.ext (neg_neg _)

theorem rev_injective : Injective rev := LeftInverse.injective rev_rev

def ends (t : Edge) := t.val = -1 ∨ t.val = 1

def seg (a : ℝ) (t : ℝ) := arc (t * width a)

variable {a : ℝ} (lo : -1 < a) (hi : a < 1)

include lo hi in
theorem seg_bound (t : Edge) : (t.val * width a)^2 < 1 := by
  have ht : t.val^2 ≤ 1 := by nlinarith [t.property.1,t.property.2]
  rw [mul_pow,width,sq_sqrt (by linarith : 0 ≤ (a+1)/2)]
  nlinarith

def piece (a : ℝ) (lo : -1 < a) (hi : a < 1) (t : Edge) : circle :=
  ⟨seg a t.val,arc_mem (seg_bound lo hi t).le⟩

theorem piece_formula (t : Edge) :
    (piece a lo hi t).val.2 = (a+1)*t.val^2-1 := by
  change 2*(t.val*width a)^2-1 = _
  rw [mul_pow,width,sq_sqrt (by linarith : 0 ≤ (a+1)/2)]
  ring

theorem piece_le (t : Edge) : (piece a lo hi t).val.2 ≤ a := by
  rw [piece_formula]
  have ht : t.val^2 ≤ 1 := by nlinarith [t.property.1,t.property.2]
  nlinarith

theorem piece_end (t : Edge) : (piece a lo hi t).val.2 = a ↔ ends t := by
  rw [piece_formula]
  constructor
  · intro h
    have hh : (a+1) * (t.val^2-1) = 0 := by linarith
    have hu := (mul_eq_zero.mp hh).resolve_left (by linarith)
    exact (mul_eq_zero.mp (show (t.val+1)*(t.val-1)=0 by nlinarith)).imp
      (fun he ↦ by linarith) (fun he ↦ by linarith)
  · rintro (h|h) <;> rw [h] <;> ring

theorem piece_injective : Injective (piece a lo hi) := by
  intro x y h
  have he := congrArg (fun z : circle ↦ coord z.val) h
  change coord (arc _) = coord (arc _) at he
  rw [coord_arc (seg_bound lo hi x),coord_arc (seg_bound lo hi y)] at he
  exact Subtype.ext (mul_right_cancel₀ (width_pos lo).ne' he)

theorem piece_range (x : circle) : x ∈ range (piece a lo hi) ↔ x.val.2 ≤ a := by
  constructor
  · rintro ⟨t,rfl⟩; exact piece_le lo hi t
  intro h
  have h₁ := h.trans_lt hi
  have hs : (coord x.val / width a)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (pow_pos (width_pos lo) 2 : 0 < width a ^2),one_mul,coord_sq x.property h₁,
      width,sq_sqrt (by linarith : 0 ≤ (a+1)/2)]
    linarith
  refine ⟨⟨coord x.val / width a,by
    constructor <;> nlinarith [sq_nonneg (coord x.val / width a - 1),
      sq_nonneg (coord x.val / width a + 1)]⟩,?_⟩
  apply Subtype.ext
  change arc (coord x.val / width a * width a) = _
  rw [div_mul_cancel₀ _ (width_pos lo).ne',arc_coord x.property h₁]

include lo hi in
theorem smooth_piece (t : Edge) : ContDiffAt ℝ ∞ (seg a) t.val :=
  (smooth_arc (seg_bound lo hi t)).comp t.val (by fun_prop)

theorem continuous_piece : Continuous (piece a lo hi) :=
  (continuous_arc.comp (continuous_subtypeVal.mul continuous_const)).subtype_mk _

end ANNS.TorusHeight.Attach

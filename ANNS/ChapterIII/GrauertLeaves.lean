module

public import ANNS.ChapterIII.GrauertTorusAtlas
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # ANNS III.2.190. The leaf through a point and its irrational holonomy -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

def pair (z w : ℂ) : H 2 := ![z,w]
def level (c : ℝ) : Set T := {x | x 0 = (c : Circle)}
def leaf (θ : ℝ) (z w : ℂ) := πθ θ (pair z w)

theorem leaf_zero (θ : ℝ) (z w : ℂ) : leaf θ z w 0 = (z.re : Circle) := rfl
theorem leaf_one (θ : ℝ) (z w : ℂ) : leaf θ z w 1 = ((z.im - θ * w.re : ℝ) : Circle) := rfl
theorem leaf_two (θ : ℝ) (z w : ℂ) : leaf θ z w 2 = (w.re : Circle) := rfl
theorem leaf_three (θ : ℝ) (z w : ℂ) : leaf θ z w 3 = (w.im : Circle) := rfl

theorem level_compact (c : ℝ) : IsCompact (level c) :=
  (isClosed_eq (continuous_apply 0) continuous_const).isCompact

theorem int_zero (k : ℤ) : ((k : ℝ) : Circle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k,by simp⟩

theorem int_mul (k : ℤ) (θ : ℝ) : (((k:ℝ) * θ : ℝ) : Circle) = k • (θ : Circle) := by
  rw [← zsmul_eq_mul,AddCircle.coe_zsmul]

def transverse (x : T) (b : Circle) : T := ![x 0,x 1 + b,x 2,x 3]

theorem transverse_cont (x : T) : Continuous (transverse x) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [transverse] <;> fun_prop

theorem wind (θ : ℝ) (z w : ℂ) (k : ℤ) :
    transverse (leaf θ z w) (k • (θ:Circle)) = leaf θ z (w - k) := by
  ext i
  fin_cases i
  · rfl
  · change leaf θ z w 1 + k • (θ:Circle) = leaf θ z (w - k) 1
    rw [leaf_one,leaf_one,Complex.sub_re,Complex.intCast_re,
      show z.im - θ * (w.re - k) = z.im - θ * w.re + k * θ by ring,
      AddCircle.coe_add,int_mul]
  · change leaf θ z w 2 = leaf θ z (w - k) 2
    rw [leaf_two,leaf_two,Complex.sub_re,Complex.intCast_re,
      AddCircle.coe_sub,int_zero,sub_zero]
  · change leaf θ z w 3 = leaf θ z (w - k) 3
    rw [leaf_three,leaf_three,Complex.sub_im,Complex.intCast_im,sub_zero]

theorem dense (i : Irrational θ) (z : ℂ) : closure (range (leaf θ z)) = level z.re := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (level_compact _).isClosed
    rintro _ ⟨w,rfl⟩
    exact leaf_zero θ z w
  intro x hx
  obtain ⟨p,rfl⟩ := (cover θ).surjective x
  change πθ θ p 0 = (z.re : Circle) at hx
  let d := πθ θ p 1 - leaf θ z (p 1) 1
  have u : transverse (leaf θ z (p 1)) d = πθ θ p := by
    ext j
    fin_cases j
    · exact hx.symm
    · exact add_sub_cancel _ _
    · rfl
    · rfl
  have h : DenseRange (fun k : ℤ => k • (θ:Circle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using i)
  have e := mem_closure_image (transverse_cont (leaf θ z (p 1))).continuousAt (h d)
  rw [u] at e
  refine closure_mono ?_ e
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  exact ⟨p 1 - k,(wind θ z (p 1) k).symm⟩

end ANNS.ChapterIII.GrauertTorus

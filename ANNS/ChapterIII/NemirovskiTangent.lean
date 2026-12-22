module

public import ANNS.ChapterIII.LeviFlat
public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.LeviQuadratic

/-! # ANNS III.2.191. A canonical spanning vector in coordinates for the complex tangent to a regular level in a surface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
open ComplexTangent Hypersurface Defining OneOne Wirtinger Levi Jet
open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Chain
open Filter Set Function
open scoped Real Topology ContDiff ComplexOrder ComplexConjugate Matrix
variable {f g : H 2 → ℝ} {x y : H 2} {M U : Set (H 2)} {q : ℝ → ℝ} {s t : ℝ}

def tangentVector (f : H 2 → ℝ) (x : H 2) : H 2 := ![-row f x 1,row f x 0]

theorem del_pair (f : H 2 → ℝ) (x v : H 2) :
    del f x v = v 0 * row f x 0 + v 1 * row f x 1 := by
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v]
  rw [map_sum,Fin.sum_univ_two,map_smul,map_smul]
  rfl

theorem tangent_mem (f : H 2 → ℝ) (x : H 2) : tangentVector f x ∈ tangent f x := by
  rw [tangent,LinearMap.mem_ker,del_pair]
  simp only [tangentVector,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem tangent_ne (hf : DifferentiableAt ℝ f x) (h : fderiv ℝ f x ≠ 0) :
    tangentVector f x ≠ 0 := by
  intro e
  have h₀ : row f x 0 = 0 := congrFun e 1
  have h₁ : row f x 1 = 0 := neg_eq_zero.mp (congrFun e 0)
  apply partial_ne_zero hf h
  apply LinearMap.ext
  intro v
  rw [del_pair,h₀,h₁,mul_zero,mul_zero,add_zero]
  rfl

/-- The tangential Levi form with the natural unnormalised vector. -/
def tangential (f : H 2 → ℝ) (x : H 2) := quad f x (tangentVector f x)

theorem tangential_eq (hf : ContDiffAt ℝ 2 f x) :
    form f x (tangentVector f x) (tangentVector f x) = (tangential f x : ℂ) := by
  rw [form,levi_matrix (smooth_lift hf)]
  exact h_quad hf _

theorem tangential_nonneg (hf : ContDiffAt ℝ 2 f x) (hp : (matrix f x).PosSemidef) :
    0 ≤ tangential f x :=
  (psd hf).mp hp _

theorem tangential_flat (hf : ContDiffAt ℝ 2 f x) (h : FlatAt f x) :
    tangential f x = 0 :=
  Complex.ofReal_eq_zero.mp ((tangential_eq hf).symm.trans
    (h _ (tangent_mem f x) _ (tangent_mem f x)))

end ANNS.ChapterIII.Nemirovski



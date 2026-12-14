module

public import ANNS.ChapterI.SimplexSliceIntegral
public import ANNS.ChapterI.OrientedTopFormIntegral
public import Mathlib.GroupTheory.Perm.Fin

/-! # Exchanging the zero vertex with a coordinate vertex of the simplex

The affine exchange is involutive, preserves the actual simplex and has
absolute Jacobian one. Its integral substitution rule is proved, not assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexCurrents

def vertexReflection (n : ℕ) (i : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (height n x)

theorem sum_update_real (n : ℕ) (i : Fin n) (x : Fin n → ℝ) (a : ℝ) :
    (∑ j,Function.update x i a j)=a+(∑ j,x j)-x i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  have H := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  linarith

theorem sum_vertexReflection (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (∑ j,vertexReflection n i x j)=1-x i := by
  rw [vertexReflection,sum_update_real,height]
  ring

theorem height_vertexReflection (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    height n (vertexReflection n i x)=x i := by
  rw [height,sum_vertexReflection]
  ring

theorem vertexReflection_involutive (n : ℕ) (i : Fin n) : Involutive (vertexReflection n i) := by
  intro x
  unfold vertexReflection at *
  rw [show height n (update x i (height n x))=x i from height_vertexReflection n i x]
  simp

theorem vertexReflection_mem (n : ℕ) (i : Fin n) {x : Fin n → ℝ} (hx : x ∈ simplex n) :
    vertexReflection n i x ∈ simplex n := by
  refine ⟨?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simpa [vertexReflection] using height_nonneg n hx
    · simpa [vertexReflection,hj] using hx.1 j
  · rw [sum_vertexReflection]
    linarith [hx.1 i]

theorem vertexReflection_image (n : ℕ) (i : Fin n) :
    vertexReflection n i '' simplex n=simplex n := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact vertexReflection_mem n i hx
  · intro x hx
    exact ⟨vertexReflection n i x,vertexReflection_mem n i hx,vertexReflection_involutive n i x⟩

def reflectionLinear (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun j ↦ if j=i then -(∑ k,ContinuousLinearMap.proj k)
    else ContinuousLinearMap.proj j)

theorem reflectionLinear_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    reflectionLinear n i x=Function.update x i (-(∑ j,x j)) := by
  ext j
  by_cases hj : j=i
  · subst j
    simp [reflectionLinear]
  · simp [reflectionLinear,hj]

theorem vertexReflection_affine (n : ℕ) (i : Fin n) :
    vertexReflection n i=(fun x ↦ Pi.single i 1+reflectionLinear n i x) := by
  funext x j
  rw [reflectionLinear_apply]
  by_cases hj : j=i
  · subst j
    simp [vertexReflection,height,sub_eq_add_neg]
  · simp [vertexReflection,hj]

theorem vertexReflection_hasFDerivAt (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (vertexReflection n i) (reflectionLinear n i) x := by
  rw [vertexReflection_affine]
  exact (reflectionLinear n i).hasFDerivAt.const_add (Pi.single i 1)

theorem reflectionLinear_square (n : ℕ) (i : Fin n) :
    (reflectionLinear n i).comp (reflectionLinear n i)=ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  apply ContinuousLinearMap.ext
  intro x
  change reflectionLinear n i (reflectionLinear n i x)=x
  rw [reflectionLinear_apply,reflectionLinear_apply,sum_update_real]
  have h : -(-(∑ j,x j)+(∑ j,x j)-x i)=x i := by ring
  rw [h]
  simp

theorem reflectionLinear_abs_det (n : ℕ) (i : Fin n) : |(reflectionLinear n i).det|=1 := by
  have H := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L.det) (reflectionLinear_square n i)
  change ((reflectionLinear n i).toLinearMap.comp (reflectionLinear n i).toLinearMap).det=LinearMap.id.det at H
  rw [LinearMap.det_comp,LinearMap.det_id] at H
  rcases mul_self_eq_one_iff.mp H with h|h <;> simp [h]

theorem integral_vertexReflection (n : ℕ) (i : Fin n) (F : (Fin n → ℝ) → ℂ) :
    (∫ x in simplex n,F (vertexReflection n i x))=∫ x in simplex n,F x := by
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume (simplex_isCompact n).measurableSet
    (fun x _ ↦ (vertexReflection_hasFDerivAt n i x).hasFDerivWithinAt)
    (vertexReflection_involutive n i).injective.injOn F
  rw [vertexReflection_image] at H
  simp only [reflectionLinear_abs_det,one_smul] at H
  exact H.symm

end ANNS.SimplexCurrents

module

public import ANNS.ChapterI.HessianCoordinateChange
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Hessian matrices and invertible coordinate changes, ANNS I.8.10

This packages the analytic chain rule as the literal matrix identity Jᵀ H J.
Invertibility of J is derived from the two local inverse identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped ContDiff Topology

namespace ANNS.HessianCoordinateChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def bilinear (f : E → ℝ) (x : E) : LinearMap.BilinForm ℝ E where
  toFun u := (hessian f x u).toLinearMap
  map_add' u v := by ext w; simp
  map_smul' a u := by ext w; simp

theorem bilinear_pullback {f : E → ℝ} {g : F → E} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hmap : MapsTo g V U) {x : F} (hx : x ∈ V) (hcrit : fderiv ℝ f (g x)=0) :
    bilinear (f ∘ g) x = (bilinear f (g x)).comp
      (fderiv ℝ g x).toLinearMap (fderiv ℝ g x).toLinearMap := by
  ext u w
  exact pullback_at_critical hU hV hf hg hmap hx hcrit u w

theorem matrix_pullback {n m : ℕ} {f : (Fin n → ℝ) → ℝ}
    {g : (Fin m → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)} {V : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hmap : MapsTo g V U) {x : Fin m → ℝ} (hx : x ∈ V) (hcrit : fderiv ℝ f (g x)=0) :
    (bilinear (f ∘ g) x).toMatrix' =
      (fderiv ℝ g x).toLinearMap.toMatrix'.transpose * (bilinear f (g x)).toMatrix' *
        (fderiv ℝ g x).toLinearMap.toMatrix' := by
  rw [bilinear_pullback hU hV hf hg hmap hx hcrit]
  exact LinearMap.BilinForm.toMatrix'_comp _ _ _

theorem isInvertible_fderiv (e : OpenPartialHomeomorph E F)
    (he : DifferentiableOn ℝ e e.source) (hi : DifferentiableOn ℝ e.symm e.target)
    {x : E} (hx : x ∈ e.source) : (fderiv ℝ e x).IsInvertible := by
  have hd := he.differentiableAt (e.open_source.mem_nhds hx)
  have hd' := hi.differentiableAt (e.open_target.mem_nhds (e.map_source hx))
  have hl : (e.symm ∘ e) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hx) (fun y hy ↦ e.left_inv hy)
  have hr : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hx))
      (fun y hy ↦ e.right_inv hy)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := fderiv ℝ e.symm (e x))
  · have h := hr.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (by simpa only [e.left_inv hx] using hd) hd',
      e.left_inv hx, fderiv_id] at h
    exact h
  · have h := hl.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hd' hd, fderiv_id] at h
    exact h

theorem matrix_congruent {n : ℕ} (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f e.target)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    {x : Fin n → ℝ} (hx : x ∈ e.source) (hcrit : fderiv ℝ f (e x)=0) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,IsUnit J ∧
      (bilinear (f ∘ e) x).toMatrix' =
        J.transpose * (bilinear f (e x)).toMatrix' * J := by
  refine ⟨(fderiv ℝ e x).toLinearMap.toMatrix',?_,?_⟩
  · rw [LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
    obtain ⟨T,hT⟩ := isInvertible_fderiv e
      (he.differentiableOn (by norm_num)) (hi.differentiableOn (by norm_num)) hx
    change Bijective (fderiv ℝ e x)
    rw [← hT]
    exact T.bijective
  · exact matrix_pullback e.open_target e.open_source hf he e.mapsTo hx hcrit

end ANNS.HessianCoordinateChange

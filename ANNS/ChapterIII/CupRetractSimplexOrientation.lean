module

public import ANNS.ChapterIII.CupRetractSimplex
import ANNS.ChapterI.NormalCrossingSigns
import Mathlib.Analysis.Convex.Topology

/-! # Orientation of a simplex retracted from Euclidean space

An injective ambient derivative along the affine simplex suffices for a
consistent unit sign. The condition is imposed only at interior points.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology
open ANNS ANNS.SimplexCurrents
open ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms Atlas.Paired

variable {p n : ℕ}

theorem oriented_of_regular {D : Opens (H n)} {σ : Model n → H n}
    (h : Near σ D) (hi : ∀ x ∈ interior (simplex (n*2)), Injective (fderiv ℝ σ x)) :
    ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ Oriented σ o := by
  have hc : ContinuousOn (jac σ) (interior (simplex (n*2))) := by
    have hd : ContDiffOn ℝ ∞ (coordinateMap σ) (interior (simplex (n*2))) :=
      (join n).symm.contDiff.comp_contDiffOn fun x hx =>
        (h.at_point (interior_subset hx)).contDiffWithinAt
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hd.continuousOn_fderiv_of_isOpen isOpen_interior (by simp))
  have hn (x) (hx : x ∈ interior (simplex (n*2))) : jac σ x ≠ 0 := by
    change LinearMap.det (fderiv ℝ (coordinateMap σ) x).toLinearMap ≠ 0
    rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot,
      (coord_hasDeriv h (interior_subset hx)).fderiv]
    exact (join n).symm.injective.comp (hi x hx)
  obtain ⟨x,hx⟩ := GeometricIteration.simplex_inside (n*2)
  have hconn := (simplex_convex (n*2)).interior.isPreconnected
  rcases lt_or_gt_of_ne (hn x hx) with hl|hg
  · refine ⟨-1,Or.inr rfl,rfl,fun y hy => ?_⟩
    have ht : jac σ y < 0 := Hypersurface.same_half hconn hc hn hx hy (b:=false) hl
    change 0 < ((-1:ℤ):ℝ) * jac σ y
    simpa using ht
  · refine ⟨1,Or.inl rfl,rfl,fun y hy => ?_⟩
    have ht : 0 < jac σ y := Hypersurface.same_half hconn hc hn hx hy (b:=true) hg
    change 0 < ((1:ℤ):ℝ) * jac σ y
    simpa using ht

variable {M : TopCat.{0}} {A : Atlas M} {b : A.Pure n}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : SmoothRetract b E) {v : Fin (p+1) → E}

theorem fderiv_emb_param {x : ModelSpace p} (hx : blend v x ∈ R.domain) :
    fderiv ℝ (R.emb ∘ R.param v) x =
      (fderiv ℝ R.proj (blend v x)).comp (blendLinear v) := by
  change fderiv ℝ (R.proj ∘ blend v) x = _
  rw [fderiv_comp x ((R.contDiffOn_proj.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt
    (by simp)) ((contDiff_blend v).differentiable (by simp) x), fderiv_blend]

theorem fderiv_chart_param (a : (line A).Display) {x : ModelSpace p}
    (hx : blend v x ∈ R.domain) (ha : R.param v x ∈ a.base) :
    fderiv ℝ (a.e ∘ R.param v) x =
      (fderiv ℝ (a.e ∘ R.ret) (blend v x)).comp (blendLinear v) := by
  have hd := (R.chart_ret a).contDiffAt ((R.isOpen_chart a).mem_nhds
    (show blend v x ∈ R.domain ∩ R.ret ⁻¹' (a.base : Set M) from ⟨hx,ha⟩))
  change fderiv ℝ ((a.e ∘ R.ret) ∘ blend v) x = _
  rw [fderiv_comp x (hd.differentiableAt (by simp))
    ((contDiff_blend v).differentiable (by simp) x), fderiv_blend]

theorem chart_param_injective (a : (line A).Display) {x : ModelSpace p}
    (hx : blend v x ∈ R.domain) (ha : R.param v x ∈ a.base)
    (hi : Injective ((fderiv ℝ R.proj (blend v x)).comp (blendLinear v))) :
    Injective (fderiv ℝ (a.e ∘ R.param v) x) := by
  have hm : blend v x ∈ R.domain ∩ R.ret ⁻¹' (a.base : Set M) := ⟨hx,ha⟩
  have hd := (R.chart_ret a).contDiffAt ((R.isOpen_chart a).mem_nhds hm)
  have he : (R.emb ∘ a.e.symm) ∘ (a.e ∘ R.param v) =ᶠ[𝓝 x] R.emb ∘ R.param v := by
    filter_upwards [(contDiff_blend v).continuous.continuousAt.preimage_mem_nhds
      ((R.isOpen_chart a).mem_nhds hm)] with z hz
    exact congrArg R.emb (a.e.left_inv (a.source hz.2))
  have hσ : DifferentiableAt ℝ (a.e ∘ R.param v) x :=
    (hd.differentiableAt (by simp)).comp x ((contDiff_blend v).differentiable (by simp) x)
  have h := fderiv_comp x ((R.contDiffAt_emb_chart a ha).differentiableAt (by simp)) hσ
  rw [he.fderiv_eq,R.fderiv_emb_param hx] at h
  rw [h] at hi
  exact fun _ _ e => hi (congrArg (fderiv ℝ (R.emb ∘ a.e.symm) ((a.e ∘ R.param v) x)) e)

theorem exists_signed_param (hv : R.Good v) (hp : p = 2*n)
    (hi : ∀ x ∈ interior (simplex p),
      Injective ((fderiv ℝ R.proj (blend v x)).comp (blendLinear v))) :
    ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ TopParameters.Signed A (R.param v) o := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨z,hz⟩ := GeometricIteration.simplex_inside p
  have hd : n = a.dim := (b _).symm.trans
    (Atlas.dim_eq a.admitted (a.source (ha z (interior_subset hz)).2))
  have he : p = a.dim * 2 := by rw [hp,hd,mul_comm]
  clear hp
  subst p
  obtain ⟨o,hu,ho⟩ := oriented_of_regular (R.near_param a ha) (fun x hx =>
    R.chart_param_injective a (ha x (interior_subset hx)).1 (ha x (interior_subset hx)).2 (hi x hx))
  exact ⟨o,hu,R.signed_param a ha ho⟩

end ANNS.ChapterIII.IntersectionCup.SmoothRetract

module

public import ANNS.ChapterIII.CupEuclideanRetract

/-! # Tangent projections from a smooth neighborhood retraction

On the embedded manifold, the derivative of the ambient retraction splits
in any display into the coordinate derivative and its left inverse.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter Topology
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} {b : A.Pure n}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : SmoothRetract b E)

def proj : E → E := R.emb ∘ R.ret

theorem proj_emb (x : M) : R.proj (R.emb x) = R.emb x := congrArg R.emb (R.left x)

theorem proj_of_mem {y : E} (hy : y ∈ range R.emb) : R.proj y = y := by
  obtain ⟨x,rfl⟩ := hy
  exact R.proj_emb x

theorem proj_mem (y : E) : R.proj y ∈ range R.emb := ⟨R.ret y,rfl⟩

theorem proj_idempotent (y : E) : R.proj (R.proj y) = R.proj y :=
  R.proj_of_mem (R.proj_mem y)

theorem contDiffOn_proj : ContDiffOn ℝ ∞ R.proj R.domain := by
  let := b.charted
  let := b.real ∞
  exact contMDiffOn_iff_contDiffOn.mp (R.smooth_emb.contMDiff.comp_contMDiffOn R.smooth_ret)

theorem contDiffAt_proj {y : E} (hy : y ∈ range R.emb) : ContDiffAt ℝ ∞ R.proj y := by
  obtain ⟨x,rfl⟩ := hy
  exact R.contDiffOn_proj.contDiffAt (R.isOpen.mem_nhds (R.mem x))

theorem fderiv_proj_idempotent {y : E} (hy : y ∈ range R.emb) (z : E) :
    fderiv ℝ R.proj y (fderiv ℝ R.proj y z) = fderiv ℝ R.proj y z := by
  have hd := (R.contDiffAt_proj hy).differentiableAt (by simp)
  have h := fderiv_comp y ((R.contDiffAt_proj (R.proj_mem y)).differentiableAt (by simp)) hd
  rw [show R.proj ∘ R.proj = R.proj from funext R.proj_idempotent, R.proj_of_mem hy] at h
  exact DFunLike.congr_fun h.symm z

section Display
variable (a : (line A).Display) {x : M}

theorem emb_mem_chart (hx : x ∈ a.base) :
    R.emb x ∈ R.domain ∩ R.ret ⁻¹' (a.base : Set M) := by
  exact ⟨R.mem x, show R.ret (R.emb x) ∈ a.base by rwa [R.left x]⟩

theorem contDiffAt_chart_ret (hx : x ∈ a.base) :
    ContDiffAt ℝ ∞ (a.e ∘ R.ret) (R.emb x) :=
  (R.chart_ret a).contDiffAt ((R.isOpen_chart a).mem_nhds (R.emb_mem_chart a hx))

theorem contDiffAt_emb_chart (hx : x ∈ a.base) :
    ContDiffAt ℝ ∞ (R.emb ∘ a.e.symm) (a.e x) :=
  (R.emb_chart a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain hx))

theorem fderiv_chart_left (hx : x ∈ a.base) :
    LeftInverse (fderiv ℝ (a.e ∘ R.ret) (R.emb x))
      (fderiv ℝ (R.emb ∘ a.e.symm) (a.e x)) := by
  have he : (a.e ∘ R.ret) ∘ (R.emb ∘ a.e.symm) =ᶠ[𝓝 (a.e x)] id := by
    filter_upwards [a.domain.isOpen.mem_nhds (a.to_domain hx)] with z hz
    change a.e (R.ret (R.emb (a.e.symm z))) = z
    rw [R.left, a.e.right_inv hz.1]
  have hd : DifferentiableAt ℝ (a.e ∘ R.ret) ((R.emb ∘ a.e.symm) (a.e x)) := by
    rw [comp_apply, a.e.left_inv (a.source hx)]
    exact (R.contDiffAt_chart_ret a hx).differentiableAt (by simp)
  have h := fderiv_comp (a.e x) hd ((R.contDiffAt_emb_chart a hx).differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_id, comp_apply, a.e.left_inv (a.source hx)] at h
  exact fun v => DFunLike.congr_fun h.symm v

theorem fderiv_proj_chart (hx : x ∈ a.base) :
    fderiv ℝ R.proj (R.emb x) = (fderiv ℝ (R.emb ∘ a.e.symm) (a.e x)).comp
      (fderiv ℝ (a.e ∘ R.ret) (R.emb x)) := by
  have he : (R.emb ∘ a.e.symm) ∘ (a.e ∘ R.ret) =ᶠ[𝓝 (R.emb x)] R.proj := by
    filter_upwards [(R.isOpen_chart a).mem_nhds (R.emb_mem_chart a hx)] with z hz
    exact congrArg R.emb (a.e.left_inv (a.source hz.2))
  have hd : DifferentiableAt ℝ (R.emb ∘ a.e.symm) ((a.e ∘ R.ret) (R.emb x)) := by
    rw [comp_apply, R.left x]
    exact (R.contDiffAt_emb_chart a hx).differentiableAt (by simp)
  have h := fderiv_comp (R.emb x) hd ((R.contDiffAt_chart_ret a hx).differentiableAt (by simp))
  rw [he.fderiv_eq, comp_apply, R.left x] at h
  exact h

theorem range_fderiv_proj_chart (hx : x ∈ a.base) :
    LinearMap.range (fderiv ℝ R.proj (R.emb x)).toLinearMap =
      LinearMap.range (fderiv ℝ (R.emb ∘ a.e.symm) (a.e x)).toLinearMap := by
  rw [R.fderiv_proj_chart a hx]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨fderiv ℝ (a.e ∘ R.ret) (R.emb x) z,rfl⟩
  · rintro _ ⟨v,rfl⟩
    refine ⟨fderiv ℝ (R.emb ∘ a.e.symm) (a.e x) v,?_⟩
    exact congrArg (fderiv ℝ (R.emb ∘ a.e.symm) (a.e x)) (R.fderiv_chart_left a hx v)

end Display

/-- The image of the tangent projection has the real dimension of the pure atlas. -/
theorem finrank_range_fderiv_proj {y : E} (hy : y ∈ range R.emb) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ R.proj y).toLinearMap) = 2 * n := by
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨a,hx⟩ := (line A).displays_cover x
  have h : Injective (fderiv ℝ (R.emb ∘ a.e.symm) (a.e x)).toLinearMap :=
    (R.fderiv_chart_left a hx).injective
  rw [R.range_fderiv_proj_chart a hx, LinearMap.finrank_range_of_inj h]
  have he : A.dim x = a.dim := Atlas.dim_eq a.admitted (a.source hx)
  rw [← he, A.real_dim x, b x]

end ANNS.ChapterIII.IntersectionCup.SmoothRetract

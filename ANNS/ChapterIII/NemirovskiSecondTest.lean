module

public import ANNS.ChapterIII.NemirovskiTangent
public import ANNS.ChapterI.HessianConvexity

/-! # ANNS III.2.191. Nonpositivity on every real line at a local maximum, hence on each complex line. -/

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

theorem second_max {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (h : ContDiffAt ℝ 2 F p) (m : IsLocalMax F p) (v : E) :
    sndD F p v v ≤ 0 := by
  by_contra! ha
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p (p + v)
  have z : L 0 = p := AffineMap.lineMap_apply_zero _ _
  have c : Continuous L := AffineMap.lineMap_continuous
  have d : ContinuousAt (fun x => Convexity.hessian F x v v) p :=
    ((Convexity.continuousAt_hessian h).clm_apply continuousAt_const).clm_apply continuousAt_const
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 2 F (L t) ∧
      0 < Convexity.hessian F (L t) v v ∧ F (L t) ≤ F p := by
    have l : Tendsto L (𝓝 0) (𝓝 p) := z ▸ c.continuousAt
    exact l.eventually ((h.eventually (by simp)).and
      ((d.eventually (lt_mem_nhds ha)).and m))
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp H
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at k
  have Hc : StrictConvexOn ℝ (Ioo (-r) r) (F ∘ L) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo _ _)
      (fun t ht => ((k ht).1.continuousAt.comp c.continuousAt).continuousWithinAt) ?_
    intro t ht
    have h₀ := k (interior_subset ht)
    have e : deriv (F ∘ L) =ᶠ[𝓝 t] fun s => fderiv ℝ F (L s) v := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
      simpa [L,Function.comp_def] using
        (Convexity.hasDerivAt_line ((k hs).1.differentiableAt (by norm_num))).deriv
    have u : HasDerivAt (fun s => fderiv ℝ F (L s) v)
        (Convexity.hessian F (L t) v v) t := by
      simpa [L] using Convexity.hasDerivAt_line_fderiv h₀.1
    change 0 < deriv (deriv (F ∘ L)) t
    rw [e.deriv_eq,u.deriv]
    exact h₀.2.1
  have hn : -r/2 ∈ Ioo (-r) r := ⟨by linarith,by linarith⟩
  have hp : r/2 ∈ Ioo (-r) r := ⟨by linarith,by linarith⟩
  have h₁ := Hc.lt_on_openSegment hn hp (by linarith) (z := 0)
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp only [smul_eq_mul]; ring⟩
  rw [Function.comp_apply,z] at h₁
  exact (not_lt_of_ge (max_le (k hn).2.2 (k hp).2.2)) h₁

theorem quad_max (hf : ContDiffAt ℝ 2 f x) (m : IsLocalMax f x) (v : H 2) :
    quad f x v ≤ 0 := by
  rw [quad_real]
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (second_max hf m v) (second_max hf m _)) (by norm_num)

end ANNS.ChapterIII.Nemirovski

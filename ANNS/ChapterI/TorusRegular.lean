module

public import ANNS.ChapterI.TorusQuartic
public import ANNS.ChapterI.RegularFiberEmbedding

/-! # I.8.11. The parametrized torus is an embedded regular fiber -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.TorusHeight

open Real SmoothSlices

def ray (p : ℝ × ℝ) (t : ℝ) : Space :=
  ((2 + t*cos p.2) * cos p.1,(2 + t*cos p.2) * sin p.1,t*sin p.2)

theorem ray_one (p : ℝ × ℝ) : ray p 1 = surface p := by simp [ray,surface,param]

theorem quartic_ray (p : ℝ × ℝ) (t : ℝ) :
    quartic (ray p t) = (t^2 - 1) * (t^2 + 15 + 8 * t * cos p.2) := by
  have h : (ray p t).1 ^ 2 + (ray p t).2.1 ^ 2 = (2 + t*cos p.2)^2 := by
    simp only [ray]
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [quartic,h]
  simp only [ray]
  rw [mul_pow t, show (sin p.2)^2 = 1 - (cos p.2)^2 from
    eq_sub_of_add_eq (sin_sq_add_cos_sq _)]
  ring

theorem transverse_ray (p : ℝ × ℝ) :
    HasDerivAt (quartic ∘ ray p) (16 * (2 + cos p.2)) 1 := by
  have ht := hasDerivAt_id' (1:ℝ)
  have h := ((ht.pow 2).sub_const 1).mul
    (((ht.pow 2).add_const 15).add ((ht.const_mul 8).mul_const (cos p.2)))
  convert h using 1
  · exact funext (quartic_ray p)
  · simp; ring

theorem regular_quartic (x : Space) (hx : quartic x = 0) :
    Surjective (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) quartic x) := by
  have hx' : x ∈ torus := zero_level ▸ (show x ∈ quartic ⁻¹' {0} from hx)
  obtain ⟨p,rfl⟩ := hx'
  have h : DifferentiableAt ℝ (ray p) 1 := by unfold ray; fun_prop
  have k := ((smooth_quartic.differentiable (by simp) (ray p 1)).hasFDerivAt.comp_hasDerivAt
    _ h.hasDerivAt).unique (transverse_ray p)
  rw [ray_one] at k
  rw [mfderiv_eq_fderiv]
  suffices Surjective (fderiv ℝ quartic (surface p)) from
    ((NormedSpace.fromTangentSpace _).symm.surjective.comp
      (this.comp (NormedSpace.fromTangentSpace _).surjective))
  intro y
  refine ⟨(y / (16 * (2 + cos p.2))) • deriv (ray p) 1,?_⟩
  rw [map_smul,k,smul_eq_mul,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (radius_pos _).ne')]

/-- The literal set of parametrized points in real three-space has an embedded
smooth structure, by the regular-level construction of I.8.1. -/
theorem embedded_torus :
    IsClosed torus ∧ ∃ (_ : ChartedSpace (FiberModel Space ℝ) ↥torus),
      IsManifold 𝓘(ℝ,FiberModel Space ℝ) ∞ ↥torus ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel Space ℝ) 𝓘(ℝ,Space) ∞
        (Subtype.val : ↥torus → Space) := by
  rw [← zero_level]
  exact regular_fiber smooth_quartic.contMDiff 0 regular_quartic

end ANNS.TorusHeight

module

public import ANNS.ChapterI.CircleFiniteRegularity
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The angle quotient is smoothly the genuine complex unit circle

The forward map is the complex exponential. A rotated logarithm supplies
the smooth local inverse at every unit vector, so no smoothness of a
topological quotient identification is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle Complex
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩
local instance : Fact (Module.finrank ℝ ℂ=1+1) := finrank_real_complex_fact'

def unitCircleHomeomorph : AddCircle (2*Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'

theorem unitCircleHomeomorph_coe (t : ℝ) :
    unitCircleHomeomorph (t : AddCircle (2*Real.pi))=Circle.exp t := rfl

theorem unitCircleHomeomorph_contMDiff :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) (𝓡 1) ∞ unitCircleHomeomorph := by
  apply ContMDiff.codRestrict_sphere
  apply (contMDiff_iff_periodic_lift (2*Real.pi)).mpr
  change ContDiff ℝ ∞ (fun t : ℝ ↦ (Circle.exp t : ℂ))
  exact contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_circleExp (m := ∞)))

def unitCircleAngle (z : Circle) : ℝ :=
  (AddCircle.equivIco (2*Real.pi) 0 (unitCircleHomeomorph.symm z)).val

theorem exp_unitCircleAngle (z : Circle) : Circle.exp (unitCircleAngle z)=z := by
  rw [← unitCircleHomeomorph_coe]
  change unitCircleHomeomorph ((AddCircle.equivIco (2*Real.pi) 0 (unitCircleHomeomorph.symm z)).val :
    AddCircle (2*Real.pi))=z
  rw [AddCircle.coe_equivIco,Homeomorph.apply_symm_apply]

def unitCircleLocalAngle (a z : Circle) : ℝ :=
  unitCircleAngle a+(Complex.log ((a : ℂ)⁻¹*(z : ℂ))).im

theorem unitCircleLocalAngle_exp (a z : Circle) : Circle.exp (unitCircleLocalAngle a z)=z := by
  rw [unitCircleLocalAngle,Circle.exp_add,exp_unitCircleAngle,Complex.log_im]
  change a*Circle.exp (Complex.arg ((a⁻¹*z : Circle) : ℂ))=z
  rw [Circle.exp_arg,mul_inv_cancel_left]

theorem unitCircleLocalAngle_contMDiffAt (a : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (unitCircleLocalAngle a) a := by
  let L : ℂ →L[ℝ] ℂ := (((a : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hm : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle ↦ (a : ℂ)⁻¹*(z : ℂ)) :=
    L.contDiff.contMDiff.comp contMDiff_coe_sphere
  have ha : (a : ℂ)⁻¹*(a : ℂ) ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ (by have h := Circle.norm_coe a; intro hz; rw [hz,norm_zero] at h; exact zero_ne_one h)]
    exact Complex.one_mem_slitPlane
  have hl : ContDiffAt ℝ ∞ Complex.log ((a : ℂ)⁻¹*(a : ℂ)) :=
    (Complex.contDiffAt_log ha).restrict_scalars ℝ
  have hlog : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℂ) ∞
      (fun z : Circle ↦ Complex.log ((a : ℂ)⁻¹*(z : ℂ))) a :=
    hl.comp_contMDiffAt (f := fun z : Circle ↦ (a : ℂ)⁻¹*(z : ℂ)) (hm a)
  have hi := Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt hlog
  exact contMDiffAt_const.add hi

theorem unitCircleHomeomorph_symm_contMDiff :
    ContMDiff (𝓡 1) 𝓘(ℝ,Fin 1 → ℝ) ∞ unitCircleHomeomorph.symm := by
  intro a
  have h := (projection_contMDiff (2*Real.pi)).contMDiffAt.comp a (unitCircleLocalAngle_contMDiffAt a)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun z ↦ by
    apply unitCircleHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    change z=unitCircleHomeomorph (unitCircleLocalAngle a z : AddCircle (2*Real.pi))
    rw [unitCircleHomeomorph_coe,unitCircleLocalAngle_exp])

def unitCircleDiffeomorph :
    AddCircle (2*Real.pi) ≃ₘ^∞⟮𝓘(ℝ,Fin 1 → ℝ),𝓡 1⟯ Circle where
  toEquiv := unitCircleHomeomorph.toEquiv
  contMDiff_toFun := unitCircleHomeomorph_contMDiff
  contMDiff_invFun := unitCircleHomeomorph_symm_contMDiff

theorem unitCircleHomeomorph_eq_toCircle (x : AddCircle (2*Real.pi)) :
    unitCircleHomeomorph x=AddCircle.toCircle x := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [unitCircleHomeomorph_coe,AddCircle.toCircle_apply_mk]
  rw [div_self CircleSobolev.circle_period_pos.ne',one_mul]

theorem fourier_unitCircle_zpow (n : ℤ) (x : AddCircle (2*Real.pi)) :
    fourier n x=(unitCircleHomeomorph x : ℂ)^n := by
  rw [fourier_apply,AddCircle.toCircle_zsmul,← unitCircleHomeomorph_eq_toCircle]
  exact Circle.coe_zpow _ _

end ANNS.CircleStandard

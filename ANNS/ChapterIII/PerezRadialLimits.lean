module

public import ANNS.ChapterIII.PerezStolz
public import ANNS.ChapterIII.UniformDirArea
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # ANNS III.3.28. The exterior map has finite energy on a collar -/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Function
open scoped Topology Real

namespace ANNS.ChapterIII.Dynamics.Perez
namespace Rays

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {R : ℝ}

def annulus (R : ℝ) := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < R}

theorem annulus_open (R : ℝ) : IsOpen (annulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_nonempty (hR : 1 < R) : (annulus R).Nonempty := by
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  refine ⟨(r : ℂ),?_⟩
  change 1 < ‖(r:ℂ)‖ ∧ ‖(r:ℂ)‖ < R
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr)]
  exact ⟨hr,hr'⟩

def density (h : ℂ → ℂ) (R : ℝ) : ℂ → ℝ :=
  (annulus R).indicator fun z => 1 + ‖deriv h z‖ ^ 2

theorem density_measurable (h : ℂ → ℂ) (R : ℝ) : Measurable (density h R) :=
  (measurable_const.add ((measurable_deriv h).norm.pow_const 2)).indicator
    (annulus_open R).measurableSet

theorem density_integrable (hh : ExteriorHolomorphic K h) (hk : IsCompact K) :
    ∃ R : ℝ, 1 < R ∧ Integrable (density h R) := by
  obtain ⟨B,hB⟩ := (isBounded_iff_subset_ball (0:ℂ)).mp hk.isBounded
  obtain ⟨r,hr,hb⟩ := hh.toExterior.outer_collar isOpen_ball hB
  have hs : annulus r ⊆ h.source := fun _ hz => hh.toExterior.source_iff.mpr hz.1
  have hi : h '' annulus r ⊆ ball 0 B := image_subset_iff.mpr fun z hz => hb z hz.1 hz.2
  have hm := (annulus_open r).measurableSet
  have hd (z : ℂ) (hz : z ∈ annulus r) : DifferentiableAt ℂ h z :=
    (hh.regular z (hs hz)).differentiableAt
  have hg : IntegrableOn (fun _ : ℂ => (1:ℝ)) (h '' annulus r) :=
    (integrableOn_const (measure_ball_ne_top (x := (0:ℂ)) (r := B))).mono_set hi
  have hu := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (h.injOn.mono hs) (fun _ => (1:ℝ))).mp hg
  have h₁ : IntegrableOn (fun _ : ℂ => (1:ℝ)) (annulus r) :=
    (integrableOn_const (measure_ball_ne_top (x := (0:ℂ)) (r := r))).mono_set
      (fun z hz => by rw [mem_ball,dist_zero_right]; exact hz.2)
  have h₂ : IntegrableOn (fun z => ‖deriv h z‖ ^ 2) (annulus r) := by
    refine hu.congr_fun ?_ hm
    intro z hz
    change |(fderiv ℝ h z).det| • (1:ℝ) = ‖deriv h z‖ ^ 2
    rw [Uniformization.Surface.Dipole.det (hd z hz),smul_eq_mul,mul_one]
  exact ⟨r,hr,(integrable_indicator_iff hm).mpr (h₁.add h₂)⟩


theorem density_positive {f : ℂ → ℂ} (hR : 1 < R) (hi : Integrable (density f R)) :
    0 < ∫ z, density f R z := by
  have hn : 0 ≤ᵐ[volume] density f R := by
    apply Eventually.of_forall
    intro z
    exact indicator_nonneg (fun _ _ => by positivity) z
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  apply lt_of_lt_of_le ((annulus_open R).measure_pos volume (annulus_nonempty hR))
  apply measure_mono
  intro z hz
  rw [mem_support,density,indicator_of_mem hz]
  positivity

def weighted (f : ℂ → ℂ) (R : ℝ) (y : Circle) (r : ℝ) : ℝ :=
  r * density f R ((r:ℂ) * y)

theorem weight_measurable (f : ℂ → ℂ) (R : ℝ) :
    MeasurableSet {y | IntegrableOn (weighted f R y) (Ioo 1 R)} := by
  apply measurableSet_integrable
  exact (measurable_snd.mul ((density_measurable f R).comp
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
      (Circle.measurable_coe.comp measurable_fst)))).stronglyMeasurable

theorem integrable_rays {f : ℂ → ℂ} (hR : 1 < R) (hi : Integrable (density f R)) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), IntegrableOn (weighted f R (Circle.exp θ)) (Ioo 1 R) := by
  let G : ℝ × ℝ → ℝ := fun p => p.1 • density f R (Complex.polarCoord.symm p)
  have hp : 0 < ∫ p in Complex.polarCoord.target, G p := by
    change 0 < ∫ p in polarCoord.target, p.1 • density f R (Complex.polarCoord.symm p)
    rw [Complex.integral_comp_polarCoord_symm]
    exact density_positive hR hi
  have hg : IntegrableOn G Complex.polarCoord.target := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hs : Ioo 1 R ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact fun p h => ⟨zero_lt_one.trans h.1.1,h.2⟩
  have hu : Integrable G ((volume.restrict (Ioo 1 R)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact hg.mono_set hs
  filter_upwards [hu.prod_left_ae] with θ hθ
  change Integrable (fun r : ℝ => r * density f R ((r:ℂ) * Circle.exp θ))
    (volume.restrict (Ioo 1 R))
  simpa only [G,Complex.polarCoord_symm_apply,smul_eq_mul,Circle.coe_exp,
    Complex.exp_ofReal_mul_I] using hθ


/-- This is precisely the projection property of the normalized length
measure, needed here for the one interval (-1/2,1/2]. -/
def ProjectsLength (ν : Measure Circle) : Prop :=
  MeasurePreserving (fun t : ℝ => Circle.exp (2 * π * t))
    (volume.restrict (Ioc (-(1:ℝ)/2) (-1/2+1))) ν

theorem project_integrable {ν : Measure Circle} (hp : ProjectsLength ν)
    {f : ℂ → ℂ} (hR : 1 < R) (hi : Integrable (density f R)) :
    ∀ᵐ y ∂ν, IntegrableOn (weighted f R y) (Ioo 1 R) := by
  have he := (ae_restrict_iff' measurableSet_Ioo).mp (integrable_rays hR hi)
  have hπ := Real.pi_pos
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (show (2*π:ℝ) ≠ 0 by positivity)).ae he
  unfold ProjectsLength at hp
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable (weight_measurable f R),
    ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae hq,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  apply ht
  rw [smul_eq_mul]
  constructor <;> nlinarith [ht'.1,ht'.2]

def velocity (f : ℂ → ℂ) (y : Circle) (r : ℝ) : ℂ :=
  deriv f ((r : ℂ) * y) * y

theorem integrable_velocity {f : ℂ → ℂ} {y : Circle}
    (hi : IntegrableOn (weighted f R y) (Ioo 1 R)) :
    IntegrableOn (velocity f y) (Ioo 1 R) := by
  refine Integrable.mono' hi ?_ ?_
  · exact (((measurable_deriv f).comp (Complex.continuous_ofReal.measurable.mul_const
      (y : ℂ))).mul_const (y:ℂ)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hnorm : ‖(r:ℂ) * y‖ = r := by
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hr.1)]
  have hm : (r:ℂ) * y ∈ annulus R := by
    change 1 < ‖(r:ℂ) * y‖ ∧ ‖(r:ℂ) * y‖ < R
    rw [hnorm]
    exact hr
  rw [velocity,norm_mul,Circle.norm_coe,mul_one,weighted,density,indicator_of_mem hm]
  set a := ‖deriv f ((r:ℂ)*y)‖
  exact (show a ≤ 1 + a^2 by nlinarith [sq_nonneg (a-1/2)]).trans
    (le_mul_of_one_le_left (by positivity) hr.1.le)

theorem velocity_derivative (hh : ExteriorHolomorphic K h) (y : Circle)
    {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun t : ℝ => h ((t:ℂ) * y)) (velocity h y r) r := by
  have hm : (r:ℂ) * y ∈ h.source := by
    rw [hh.toExterior.source_iff,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr)]
    exact hr
  have he := (hh.regular _ hm).differentiableAt.hasDerivAt.comp (r : ℂ)
    ((hasDerivAt_id' (r : ℂ)).mul_const (y : ℂ))
  simpa only [Function.comp_def,one_mul,velocity] using he.comp_ofReal


theorem along_radius (hh : ExteriorHolomorphic K h) {y : Circle} (hR : 1 < R)
    (hi : IntegrableOn (weighted h R y) (Ioo 1 R)) :
    ∃ a, AlongRadius h y a := by
  obtain ⟨b,hb,hb'⟩ := exists_between hR
  have hv := integrable_velocity hi
  have hI : IntervalIntegrable (velocity h y) volume 1 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hv.mono_set fun _ hx => ⟨hx.1,hx.2.trans_lt hb'⟩)
  let F := fun r : ℝ => h ((r:ℂ) * y)
  let A := fun r : ℝ => ∫ t in b..r, velocity h y t
  have hc : ContinuousOn A (Icc 1 b) := by
    rw [← uIcc_of_le hb.le]
    exact intervalIntegral.continuousOn_primitive_interval' hI right_mem_uIcc
  have hm : Tendsto A (𝓝[>] 1) (𝓝 (A 1)) := by
    have h1 : Icc (1:ℝ) b ∈ 𝓝[>] 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
        with x hx hx'
      exact ⟨le_of_lt hx,le_of_lt hx'⟩
    exact (hc 1 ⟨le_rfl,hb.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem h1)
  refine ⟨A 1 + F b,?_⟩
  apply (hm.add_const (F b)).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with x hx hx'
  have hx₁ : 1 < x := hx
  have hx₂ : x < b := hx'
  have hd : ∀ t ∈ uIcc b x, HasDerivAt F (velocity h y t) t := by
    rw [uIcc_of_ge hx₂.le]
    exact fun t ht => velocity_derivative hh y (hx₁.trans_le ht.1)
  have hi' : IntervalIntegrable (velocity h y) volume b x :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₂.le).mpr
      (hv.mono_set fun _ ht => ⟨hx₁.trans ht.1,ht.2.trans_lt hb'⟩)).symm
  change A x + F b = F x
  unfold A
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi',sub_add_cancel]

end Rays

theorem exterior_radial_limits {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    {ν : Measure Circle} (hp : Rays.ProjectsLength ν) (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) : ∀ᵐ y ∂ν, ∃ a, AlongRadius h y a := by
  obtain ⟨R,hR,hi⟩ := Rays.density_integrable hh hk
  exact (Rays.project_integrable hp hR hi).mono fun _ hy => Rays.along_radius hh hR hy

/-- The non-tangential boundary values exist for normalized angular length.
No a.e. convergence or boundary regularity assumption is needed. -/
theorem lemma_3_28 {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    {ν : Measure Circle} (hp : Rays.ProjectsLength ν) (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ p : Circle → frontier K, BoundaryValues h ν p :=
  boundary_values_of_radial hh hk hn (exterior_radial_limits hp hh hk)

end ANNS.ChapterIII.Dynamics.Perez

module

public import ANNS.ChapterIII.UniformDirWeak

/-! # ANNS III.2.176. Local holomorphic primitives of weakly closed fields. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def Primitive (D : Surface A) (S : Set X) (W : X → ℂ) (F : X → ℂ) : Prop :=
  (∀ y ∈ S,A.Good F y) ∧ D.grad (fun y => (F y).re) =ᵐ[D.μ.restrict S] W

theorem primitive_ball [T2Space X] (hu : ball z r ⊆ (D.c i).target)
    (hm : Measurable W) (hw : D.Weak W ((D.c i).symm '' ball z r))
    (hl : MemLp W 2 (D.μ.restrict ((D.c i).symm '' ball z r))) :
    ∃ F,D.Primitive ((D.c i).symm '' ball z r) W F := by
  let e := D.c i
  obtain ⟨k,hk,he⟩ := Planar.weyl isOpen_ball
    (integrable_read measurableSet_ball hu measure_ball_lt_top hm hl) (weak_read hu hm hw)
  obtain ⟨g,hg⟩ := hk.differentiableOn.isExactOn_ball
  have ha : AnalyticOnNhd ℂ g (ball z r) :=
    (show DifferentiableOn ℂ g (ball z r) from
      fun y hy => (hg y hy).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hh (y : ℂ) (hy : y ∈ ball z r) : A.Good (g ∘ e) (e.symm y) := by
    refine (line_good.mpr (show AnalyticAt ℂ g (e (e.symm y)) from ?_)).comp
      (line_iff.mpr (TranslationCurve.chart_good (e.map_target (hu hy))))
    rw [e.right_inv (hu hy)]
    exact ha _ hy
  refine ⟨g ∘ e,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hh y hy
  apply ae_chart measurableSet_ball hu
  filter_upwards [ae_restrict_mem measurableSet_ball,he] with y hy h
  rw [indicator_of_mem hy] at h
  have ht := hu hy
  have hr := (D.analytic (hh y hy)).re
  rw [grad_chart ht hr]
  have heq : (fun x => ((g ∘ e) x).re) ∘ e.symm =ᶠ[𝓝 y] fun z => (g z).re := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    simp only [comp_apply,e.right_inv hz]
  have hk' : Planar.grad (fun y => (g y).re) y = k y := Planar.grad_re (hg y hy)
  rw [Planar.grad_congr heq,hk',← h,read,mul_div_cancel₀ _ (frame_ne (e.map_target ht))]

theorem primitive_near [T2Space X] (hx : S ∈ 𝓝 x)
    (hm : Measurable W) (hw : D.Weak W S) (hl : MemLp W 2 (D.μ.restrict S)) :
    ∃ T ∈ 𝓝 x, IsOpen T ∧ T ⊆ S ∧ ∃ F,D.Primitive T W F := by
  let e := D.c x
  have h := D.center x
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (e.open_target.mem_nhds (e.map_source h)) (e.tendsto_symm h hx))
  have hs : e.symm '' ball (e x) r ⊆ S := image_subset_iff.mpr (he.trans inter_subset_right)
  have ho := e.symm.isOpen_image_of_subset_source isOpen_ball (he.trans inter_subset_left)
  exact ⟨_,ho.mem_nhds ⟨_,mem_ball_self hr,e.left_inv h⟩,ho,hs,
    primitive_ball (he.trans inter_subset_left) hm (fun v hv he => hw v hv (he.trans hs))
      (hl.mono_measure (Measure.restrict_mono hs le_rfl))⟩

end Surface

end ANNS.ChapterIII.Uniformization

module

public import ANNS.ChapterIII.UniformOpen

/-! # ANNS III.2.176. An ordinary sheet inside any nonempty finite patch. -/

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

namespace Pole

variable {p : X} (P : Pole A p F)

theorem ordinary (ha : AnalyticAt ℂ f z) (hv : ¬ f =ᶠ[𝓝 z] fun _ => f z)
    (hu : U ∈ 𝓝 z) : ∃ S : Set ℂ, S ⊆ U ∧ IsOpen S ∧ S.Nonempty ∧ InjOn f S := by
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem hu ha.eventually_analyticAt)
  have hd : ∃ y ∈ ball z r, deriv f y ≠ 0 := by
    by_contra! he
    have hb (x : ℂ) (hx : x ∈ ball z r) : fderivWithin ℂ f (ball z r) x = 0 := by
      rw [fderivWithin_of_isOpen isOpen_ball hx]
      apply ContinuousLinearMap.ext
      intro y
      rw [fderiv_eq_smul_deriv,he _ hx,smul_zero]
      rfl
    apply hv
    filter_upwards [ball_mem_nhds z hr] with x hx
    exact (convex_ball _ _).is_const_of_fderivWithin_eq_zero
      (fun _ h => (ht h).2.differentiableAt.differentiableWithinAt) hb hx (mem_ball_self hr)
  obtain ⟨y,hy,d⟩ := hd
  have he := (ht hy).2.hasStrictDerivAt.eventually_left_inverse d
  obtain ⟨S,hS,hSo,hyS⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hy) he)
  exact ⟨S,fun _ h => (ht (hS h).1).1,hSo,⟨y,hyS⟩,
    fun _ hi _ hj h => ((hS hi).2.symm.trans (congrArg _ h)).trans (hS hj).2⟩

variable [T1Space X] [PreconnectedSpace X] {W : Set X}

include P in
theorem sheet (b₁ : A.Pure 1) (hx : x ≠ p) (hW : W ∈ 𝓝 x) :
    ∃ S : Set X, S ⊆ W ∧ IsOpen S ∧ S.Nonempty ∧ InjOn F S := by
  let d := chart b₁ x
  have hm := TranslationCurve.center b₁ x
  have hv : ¬ (F ∘ d.symm) =ᶠ[𝓝 (d x)] fun _ => (F ∘ d.symm) (d x) := by
    intro h
    apply P.varies_at hx ((F ∘ d.symm) (d x))
    filter_upwards [(d.continuousAt hm).eventually h,d.eventually_left_inverse hm] with y e hy
    exact (congrArg F hy).symm.trans e
  obtain ⟨S,hS,hSo,hSn,hSi⟩ := ordinary ((good_chart_iff hm).mp (P.good x hx)) hv
    (inter_mem (d.open_target.mem_nhds (d.map_source hm)) (d.tendsto_symm hm hW))
  refine ⟨d.symm '' S,image_subset_iff.mpr (hS.trans inter_subset_right),
    d.symm.isOpen_image_of_subset_source hSo (hS.trans inter_subset_left),hSn.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  exact congrArg d.symm (hSi hx hy h)

include P in
theorem opens (b₁ : A.Pure 1) (ho : IsOpen W) (hp : p ∉ W) : IsOpen (F '' W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact P.nhds b₁ (fun e => hp (e ▸ hx)) (image_mem_map (ho.mem_nhds hx))

end Pole

end ANNS.ChapterIII.Uniformization

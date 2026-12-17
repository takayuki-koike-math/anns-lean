module

public import ANNS.ChapterIII.LeviComposition
public import ANNS.ChapterIII.BiholomorphicDifferential
public import ANNS.ChapterIII.FrameSpectrum

/-! # ANNS III.1, p.375. Defining functions, tangent spaces and formula (128) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining Jacobian

variable {n m r : ℕ} {F : H n → H m} {G : H m → H n} {x : H n} {ρ : H m → ℝ}
  {U : Set (H n)} {V M : Set (H m)}

theorem tangent_pull_iff (hr : DifferentiableAt ℝ ρ (F x)) (hf : DifferentiableAt ℂ F x)
    (u : H n) : u ∈ tangent (ρ ∘ F) x ↔ fderiv ℂ F x u ∈ tangent ρ (F x) := by
  rw [tangent_iff,tangent_iff]
  change D (lift ρ ∘ F) x u = 0 ↔ _
  rw [D_chain (show DifferentiableAt ℝ (lift ρ) (F x) from
    Complex.ofRealCLM.differentiableAt.comp _ hr) hf]

theorem tangent_image (hr : DifferentiableAt ℝ ρ (F x))
    (h : Biholomorphic F G U V) (hx : x ∈ U) :
    (tangent (ρ ∘ F) x).map (fderiv ℂ F x).toLinearMap = tangent ρ (F x) := by
  have hf := (h.forward x hx).differentiableAt
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (tangent_pull_iff hr hf w).mp hw
  · intro hu
    refine ⟨fderiv ℂ G (F x) u,?_,h.right_deriv hx u⟩
    apply (tangent_pull_iff hr hf _).mpr
    rw [h.right_deriv hx]
    exact hu

theorem defining_pull (hr : Defines M 2 ρ (F x)) (h : Biholomorphic F G U V) (hx : x ∈ U) :
    Defines (U ∩ F ⁻¹' M) 2 (ρ ∘ F) x := by
  have hf := h.forward x hx
  have ha : ContDiffAt ℝ 2 ρ (F x) := Filter.Eventually.self_of_nhds hr.regularity
  have hc : ContDiffAt ℝ 2 (ρ ∘ F) x :=
    ha.comp x ((hf.contDiffAt (n := 2)).restrict_scalars ℝ)
  refine ⟨⟨hx,hr.mem⟩,hc.eventually (by simp),?_,?_⟩
  · filter_upwards [h.source.eventually_mem hx,hf.continuousAt.eventually hr.zeroSet] with y hy hz
    exact (and_iff_right hy).trans hz
  · intro he
    apply hr.regular
    ext u
    have hd := ((ha.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    have hv := DFunLike.congr_fun (hd.symm.trans he) (fderiv ℂ G (F x) u)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
      zero_apply,h.right_deriv hx] using hv

theorem formula_128 (hr : ContDiffAt ℝ 2 ρ (F x)) (hf : AnalyticAt ℂ F x)
    (u v : H n) : form (ρ ∘ F) x u v =
      form ρ (F x) (fderiv ℂ F x u) (fderiv ℂ F x v) :=
  levi_comp (smooth_lift hr) hf u v

theorem flatAt_pull (hr : ContDiffAt ℝ 2 ρ (F x)) (h : Biholomorphic F G U V) (hx : x ∈ U) :
    FlatAt (ρ ∘ F) x ↔ FlatAt ρ (F x) := by
  have ht := tangent_image (hr.differentiableAt (by norm_num)) h hx
  constructor
  · intro h' u hu v hv
    rw [← ht] at hu hv
    obtain ⟨z,hz,rfl⟩ := hu
    obtain ⟨w,hw,rfl⟩ := hv
    exact (formula_128 hr (h.forward _ hx) z w).symm.trans (h' z hz w hw)
  · intro h' u hu v hv
    rw [formula_128 hr (h.forward _ hx)]
    apply h'
    · rw [← ht];exact ⟨_,hu,rfl⟩
    · rw [← ht];exact ⟨_,hv,rfl⟩

end ANNS.ChapterIII.Hypersurface

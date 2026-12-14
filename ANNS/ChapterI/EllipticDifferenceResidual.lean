module

public import ANNS.ChapterI.EllipticDifferenceLower

/-! # Rapid L² residuals and smooth right hand sides

Any fixed number of translations costs at most the corresponding power of the inverse mesh.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

def RapidNull (U : Set (Chart n)) (F : ℕ → Chart n → ℂ) :=
  ∀ p : ℕ,LocallyNull U (fun t x ↦ (stepSize t : ℂ)⁻¹ ^ p * F t x)

theorem RapidNull.delta (hf : RapidNull U F) (hU : IsOpen U) (i : Fin n) :
    RapidNull U (EllipticLocal.delta i F) := by
  intro p
  refine (((hf (p+1)).moves hU i).sub (hf (p+1))).congr ?_
  intro t x _
  simp only [moves,EllipticLocal.delta,pow_succ]
  ring

theorem RapidNull.all (hf : RapidNull U F) (hU : IsOpen U) (w : List (Fin n)) :
    LocallyNull U (quotients w F) := by
  have h : RapidNull U (quotients w F) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact ih.delta hU i
  simpa only [pow_zero,one_mul] using h 0

theorem LocallyNull.scale {σ : ℕ → ℂ} (hf : LocallyNull U F)
    (hs : Tendsto σ atTop (𝓝 0)) : LocallyNull U (fun t x ↦ σ t * F t x) := by
  intro K hk hK
  exact (hf _ hk hK).mul_family (D := 1)
    ((hs.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))).mono fun _ h _ _ ↦ h.le)

theorem LocallyNull.scalar {σ : ℕ → ℂ} (hs : Tendsto σ atTop (𝓝 0)) :
    LocallyNull U (fun t _ ↦ σ t) := by
  intro K _ hK
  let u : L2Chart n := indicatorConstLp 2 hK.measurableSet
    (hK.measure_lt_top (μ := volume)).ne (1 : ℂ)
  have hu : u =ᵐ[volume] K.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  refine ⟨fun t ↦ σ t • u,?_,Eventually.of_forall fun t ↦ ?_⟩
  · simpa using (hs.smul_const u).norm
  · filter_upwards [hu,Lp.coeFn_smul (σ t) u] with x hx he h
    simp only [he,Pi.smul_apply,hx,indicator_of_mem h,smul_eq_mul,mul_one,le_refl]

theorem quotients_rapid_add {σ : ℕ → ℂ} {g : Chart n → ℂ}
    (hU : IsOpen U) (hs : Tendsto σ atTop (𝓝 0)) (hg : ContDiff ℝ ∞ g)
    (hr : RapidNull U (fun t x ↦ F t x - σ t * g x))
    (w : List (Fin n)) : LocallyNull U (quotients w F) := by
  have hh := hr.all hU w
  rw [quotients_sub,quotients_scale] at hh
  have h : LocallyNull U (fun t x ↦ σ t * quotients w (fun _ ↦ g) t x) := by
    intro K hk hK
    obtain ⟨D,hD⟩ := regularFactor_of_smooth hg w K hK
    exact ((LocallyNull.scalar hs K hk hK).mul_family hD).congr fun _ _ _ ↦ mul_comm _ _
  exact (hh.add h).congr fun _ _ _ ↦ sub_add_cancel _ _

end ANNS.EllipticLocal

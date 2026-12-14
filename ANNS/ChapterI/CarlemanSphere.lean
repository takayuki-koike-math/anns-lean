module

public import ANNS.ChapterI.CarlemanForms

/-! # Compact-sphere estimates with no nonzero dimension assumption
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

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {x : X n}

theorem normalize {z : X n} (hz : z ≠ 0) :
    ‖z‖⁻¹ • z ∈ sphere (0 : X n) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem nonzero {z : X n} (hz : z ∈ sphere (0 : X n) 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem large_factor (Q P : X n → ℝ) (hc : Continuous Q) (hd : Continuous P)
    (hp : ∀ z,z ≠ 0 → 0 < Q z) :
    ∃ H : ℝ,∀ z ∈ sphere (0 : X n) 1,P z < H * Q z := by
  have hh : ContinuousOn (fun z ↦ P z / Q z) (sphere (0 : X n) 1) :=
    hd.continuousOn.div hc.continuousOn (fun z hz ↦ (hp z (nonzero hz)).ne')
  obtain ⟨H,hH⟩ := (isCompact_sphere (0 : X n) 1).bddAbove_image hh
  refine ⟨H+1,fun z hz ↦ (div_lt_iff₀ (hp z (nonzero hz))).mp ?_⟩
  exact lt_of_le_of_lt (hH (mem_image_of_mem _ hz)) (lt_add_one H)

theorem uniform_sphere (P : X n → X n → ℝ)
    (hc : Continuous (fun t : X n × X n ↦ P t.1 t.2))
    (hp : ∀ z ∈ sphere (0 : X n) 1,0 < P x z) :
    ∀ᶠ y in 𝓝 x,∀ z ∈ sphere (0 : X n) 1,0 < P y z := by
  obtain ⟨s,t,hs,_,hx,ht,hst⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_sphere (0 : X n) 1) (isOpen_lt continuous_const hc)
    (by rintro ⟨y,z⟩ ⟨h,hz⟩; change y = x at h; subst y; exact hp _ hz)
  filter_upwards [hs.mem_nhds (hx (mem_singleton x))] with y hy z hz
  exact hst (show (y,z) ∈ s ×ˢ t from ⟨hy,ht hz⟩)

end ANNS.Carleman

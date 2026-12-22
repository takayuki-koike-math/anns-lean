module

public import ANNSUeda.Suspension.LiftJet

/-! # ANNS IV.7. A normalized holomorphic solution on a neighborhood of the strip. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

/-- The neighborhood need not contain a product of the whole infinite
strip with one fixed disk. Only compact pieces will be used below. -/
structure Solution where
  U : Set (ℂ × ℂ)
  sub : U ⊆ S.window
  isOpen : IsOpen U
  zero : ∀ z ∈ S.strip, (z,(0:ℂ)) ∈ U
  H : ℂ × ℂ → ℂ
  regular : ∀ p ∈ U, ContDiffAt ℂ ∞ H p
  vanishes : ∀ z ∈ S.strip, H (z,0) = 0
  normalized : ∀ z ∈ S.strip, HasDerivAt (fun t => H (z,t)) 1 0
  action : ∀ {p q},p ∈ U → q ∈ U → S.Related p q → H p = S.factor p q * H q

open Lift

theorem lift_solution {hu : ‖S.μ‖ = 1} (h : (S.system hu).Linearizes) :
    Nonempty S.Solution := by
  obtain ⟨J,_,Ω,B,ι,_,hm,hl⟩ := h
  have hzero (z : ℂ) (hz : z ∈ S.strip) : represented B (z,0) :=
    mem_iUnion.mp (B.covers ((S.point_center (S.middle hz)).mpr rfl))
  let U := S.window ∩ {p | represented B p}
  refine ⟨U,inter_subset_left,?_,fun z hz => ⟨S.middle hz,hzero z hz⟩,sectionValue B ι,?_,?_,?_,
    fun hp hq h' => action hm hl hp.1 hq.1 h' hp.2⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,i,hi⟩
    filter_upwards [S.open_window.mem_nhds hp,
      (S.point_hol hp).continuousAt.preimage_mem_nhds ((B.isOpen i).mem_nhds hi)] with t ht hu'
    exact ⟨ht,i,hu'⟩
  · rintro p ⟨hp,i,hi⟩
    have h₁ := (B.holomorphic i).contMDiffAt ((B.isOpen i).mem_nhds hi)
    have h₂ : ContDiffAt ℂ ∞ (B.coord i ∘ S.point) p :=
      (h₁.comp p (S.point_hol hp)).contDiffAt
    exact (contDiffAt_const.mul h₂).congr_of_eventuallyEq (near hm hl hp hi)
  · intro z hz
    obtain ⟨i,hi⟩ := hzero z hz
    have hw := (B.zero_iff i _ hi).mpr ((S.point_center (S.middle hz)).mpr rfl)
    rw [local_eq hm hl (S.middle hz) hi,localValue,hw,mul_zero]
  · intro z hz
    obtain ⟨i,hi⟩ := hzero z hz
    have hh : S.point (z,0) ∈ (S.chart (ι i)).source := hm.sub i hi
    have hp := S.middle hz
    have hr := (S.point_eq hp (S.chart_window hh)).mp (S.point_chart hh).symm
    have he := (S.factor_mul hp hp hr (S.related_symm hr)).trans (S.factor_self _)
    have hf := (first_jet hm hz hi).const_mul (S.factor (z,0) (S.chart (ι i) (S.point (z,0))))
    rw [he] at hf
    have ht : ContinuousAt (fun t : ℂ => (z,t)) 0 := (continuous_const.prodMk continuous_id).continuousAt
    exact hf.congr_of_eventuallyEq (ht.eventually (near hm hl hp hi))

end Data

end
end ANNS.ChapterIV.Suspension

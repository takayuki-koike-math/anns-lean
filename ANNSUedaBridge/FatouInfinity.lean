module

public import ANNSUedaBridge.FatouPetal

/-! # ANNS III.3.16. Estimates on right half-planes. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

/-- Uniformly as the real part increases to infinity, with no restriction
on the imaginary part. -/
def right : Filter ℂ := Filter.comap Complex.re atTop

theorem re_right : Tendsto Complex.re right atTop := tendsto_comap

theorem norm_right : Tendsto (fun z : ℂ => ‖z‖) right atTop :=
  tendsto_atTop_mono Complex.re_le_norm re_right

theorem right_inf : Tendsto (id : ℂ → ℂ) right (Bornology.cobounded ℂ) :=
  tendsto_norm_atTop_iff_cobounded.mp norm_right

theorem half_right (R : ℝ) : ∀ᶠ z in right, z ∈ Half R := re_right.eventually (eventually_gt_atTop _)

theorem on_half {P : ℂ → Prop} (h : ∀ᶠ z in right, P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Half R, P z := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨r,hr⟩ := mem_atTop_sets.mp hs
  exact ⟨max 1 r,zero_lt_one.trans_le (le_max_left _ _),
    fun _ hz => he (hr _ ((le_max_right _ _).trans (le_of_lt hz)))⟩

theorem tends_right {α : Type*} {l : Filter α} {s : α → ℂ}
    (h : Tendsto (fun x => (s x).re) l atTop) : Tendsto s l right :=
  tendsto_comap_iff.mpr h

theorem real_right : Tendsto (fun x : ℝ => (x:ℂ)) atTop right :=
  tends_right (by simp only [Complex.ofReal_re];exact tendsto_id)

theorem ne_right : ∀ᶠ z in right, z ≠ 0 :=
  (half_right 0).mono fun _ => half_ne le_rfl

end Fatou
end
end ANNS.ChapterIII.Dynamics

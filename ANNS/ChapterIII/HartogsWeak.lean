module

public import ANNS.ChapterIII.HartogsExpansion
public import ANNS.ChapterIII.DbarSolution

/-! # ANNS III.1.18 and III.1.19 in the standard coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

namespace ANNS.ChapterIII

open Filter Set Metric
open scoped Topology NNReal Classical

open MeasureTheory LineDeriv WeakWirtinger LocalWeakWirtinger
open scoped ContDiff SchwartzMap

open Hartogs CauchyRiemann ANNS.ChapterIII.PowerSeries

variable {n : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

/-- The underlying measure, expressed in the Euclidean coordinates of I.8.37. -/
def aeOn (D : Set (Fin n → ℂ)) (f g : (Fin n → ℂ) → ℂ) : Prop :=
  (f ∘ coords n) =ᵐ[volume.restrict (coords n ⁻¹' D)] (g ∘ coords n)

theorem separate_iff_coords (hD : IsOpen D) :
    Separate D f ↔ AnalyticOnNhd ℂ (f ∘ coords n) (coords n ⁻¹' D) := by
  rw [separate_iff_analytic hD]
  constructor
  · exact fun h x hx ↦ (h _ hx).comp ((coords n).analyticAt x)
  · intro h x hx
    have hm : (coords n).symm x ∈ coords n ⁻¹' D := by
      simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using
      (h _ hm).comp ((coords n).symm.analyticAt x)

theorem theorem_1_18_i_iii (hD : IsOpen D) :
    Separate D f ↔ SmoothSolution (coords n ⁻¹' D) (f ∘ coords n) :=
  (separate_iff_coords hD).trans (smooth_iff_analytic (hD.preimage (coords n).continuous)).symm

theorem remark_1_19 (hD : IsOpen D) :
    WeakSolution (coords n ⁻¹' D) (f ∘ coords n) ↔
      ∃ g, Separate D g ∧ aeOn D g f ∧ ∀ h, Separate D h → aeOn D h f → EqOn h g D := by
  have ho := hD.preimage (coords n).continuous
  constructor
  · intro hw
    obtain ⟨g,hg,he,hu⟩ := CauchyRiemann.remark_1_19 ho hw
    refine ⟨g ∘ (coords n).symm,(separate_iff_coords hD).mpr ?_,?_,?_⟩
    · simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using hg
    · simpa only [aeOn,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using he
    · intro h hh he' x hx
      have hm : (coords n).symm x ∈ coords n ⁻¹' D := by
        simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
      simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
        hu _ ((separate_iff_coords hD).mp hh) he' hm
  · rintro ⟨g,hg,he,_⟩
    exact (weak_iff_analytic_representative ho).mpr ⟨_,(separate_iff_coords hD).mp hg,he⟩

/-- The fourth clause is a statement about an a.e. class, as in Remark III.1.19.
No continuity hypothesis is imposed on a separately holomorphic function. -/
theorem theorem_1_18 (hD : IsOpen D) :
    (Separate D f ↔ UniformSeries D f) ∧
    (Separate D f ↔ SmoothSolution (coords n ⁻¹' D) (f ∘ coords n)) ∧
    (Separate D f → WeakSolution (coords n ⁻¹' D) (f ∘ coords n)) ∧
    (WeakSolution (coords n ⁻¹' D) (f ∘ coords n) ↔
      ∃ g, Separate D g ∧ aeOn D g f ∧ ∀ h, Separate D h → aeOn D h f → EqOn h g D) :=
  ⟨theorem_1_18_i_ii hD,theorem_1_18_i_iii hD,
    fun h ↦ ((theorem_1_18_i_iii hD).mp h).weak (hD.preimage (coords n).continuous),
    remark_1_19 hD⟩

theorem theorem_1_18_continuous (hD : IsOpen D) (hf : ContinuousOn f D) :
    Separate D f ↔ WeakSolution (coords n ⁻¹' D) (f ∘ coords n) :=
  (separate_iff_coords hD).trans (weak_iff_of_continuous (hD.preimage (coords n).continuous)
    (hf.comp (coords n).continuous.continuousOn (fun _ hx ↦ hx))).symm

end ANNS.ChapterIII

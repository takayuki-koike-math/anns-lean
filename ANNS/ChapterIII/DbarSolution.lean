module

public import ANNS.ChapterIII.DbarCoordinate

/-! # ANNS III.1.18–19. Analytic representatives of the weak solutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

namespace ANNS.ChapterIII.CauchyRiemann

open Filter Set Metric
open scoped Topology NNReal Classical

open MeasureTheory LineDeriv WeakWirtinger LocalWeakWirtinger
open scoped ContDiff SchwartzMap

variable {n : ℕ} {D : Set (Space n)} {f g : Space n → ℂ}

theorem smooth_iff_analytic (hD : IsOpen D) :
    SmoothSolution D f ↔ AnalyticOnNhd ℂ f D := by
  constructor
  · intro hs x hx
    have h := ((separate_coords_iff hs.1 hD).mpr hs).analytic
      (hD.preimage (coords n).symm.continuous)
    have hm : coords n x ∈ (coords n).symm ⁻¹' D := by
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (h _ hm).comp ((coords n).analyticAt x)
  · intro ha
    have hf : ContDiffOn ℝ ∞ f D :=
      (ha.contDiffOn (n := ∞) hD.uniqueDiffOn).restrict_scalars ℝ
    exact (separate_coords_iff hf hD).mp
      (Hartogs.of_analytic fun y hy ↦ (ha _ hy).comp ((coords n).symm.analyticAt y))

theorem weak_iff_analytic_representative (hD : IsOpen D) :
    WeakSolution D f ↔ ∃ g, AnalyticOnNhd ℂ g D ∧ g =ᵐ[volume.restrict D] f := by
  simp only [weak_iff_smooth_representative hD,smooth_iff_analytic hD]

/-- The uniqueness of the representative in III.1.19 is uniqueness on the given open set. -/
theorem remark_1_19 (hD : IsOpen D) (hf : WeakSolution D f) :
    ∃ g, AnalyticOnNhd ℂ g D ∧ g =ᵐ[volume.restrict D] f ∧
      ∀ h, AnalyticOnNhd ℂ h D → h =ᵐ[volume.restrict D] f → EqOn h g D := by
  obtain ⟨g,hg,he⟩ := (weak_iff_analytic_representative hD).mp hf
  exact ⟨g,hg,he,fun _ hh he' ↦ Measure.eqOn_open_of_ae_eq (he'.trans he.symm)
    hD hh.continuousOn hg.continuousOn⟩

theorem weak_iff_of_continuous (hD : IsOpen D) (hc : ContinuousOn f D) :
    WeakSolution D f ↔ AnalyticOnNhd ℂ f D := by
  constructor
  · intro hw
    obtain ⟨g,hg,he⟩ := (weak_iff_analytic_representative hD).mp hw
    intro x hx
    apply (hg x hx).congr
    filter_upwards [hD.mem_nhds hx] with y hy using
      Measure.eqOn_open_of_ae_eq he hD hg.continuousOn hc hy
  · intro ha
    exact (weak_iff_analytic_representative hD).mpr ⟨_,ha,EventuallyEq.rfl⟩

end ANNS.ChapterIII.CauchyRiemann

module

public import ANNS.ChapterIII.ClassicalDbar
public import ANNS.ChapterI.LocalDbarSmoothRegularity

/-! # ANNS III.1.18(iii),(iv). Smooth representatives of weak solutions -/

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

/-- ANNS III.1.18(iii), with the same real-coordinate operator as I.8.39. -/
def SmoothSolution (D : Set (Space n)) (f : Space n → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f D ∧ ∀ j, EqOn (LocalConvolution.dbar j f) (fun _ ↦ 0) D

/-- ANNS III.1.18(iv). Both conditions descend through almost-everywhere equality. -/
def WeakSolution (D : Set (Space n)) (f : Space n → ℂ) : Prop :=
  LocalLp.On f 2 volume D ∧ ∀ j, HasDbarOn D f (fun _ ↦ 0) j

theorem WeakSolution.congr (hf : WeakSolution D f) (hD : IsOpen D)
    (h : f =ᵐ[volume.restrict D] g) : WeakSolution D g :=
  ⟨hf.1.congr h,fun j ↦ (hf.2 j).congr hD.measurableSet h EventuallyEq.rfl⟩

/-- Uniqueness of a continuous weak derivative, tested on real bumps coerced to ℂ. -/
theorem dbar_zero_of_weak (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (j : Fin n)
    (hw : HasDbarOn D f (fun _ ↦ 0) j) :
    EqOn (LocalConvolution.dbar j f) (fun _ ↦ 0) D := by
  have hc := (dbar_contDiffOn hD hf j).continuousOn
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hD hc continuousOn_const
  apply (ae_restrict_iff' hD.measurableSet).mpr
  apply hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrableOn hD.measurableSet (μ := volume))
  intro ψ hψ hcψ htψ
  have hz := map_zero Complex.ofRealCLM
  have hcomp := hcψ.comp_left hz
  let φ := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
  have hsub : tsupport (φ : Space n → ℂ) ⊆ D := (tsupport_comp_subset hz ψ).trans htψ
  have he := (weak_classical hD hf j φ hcomp hsub).trans (hw φ hcomp hsub).symm
  change ∫ x, (ψ x : ℂ) • LocalConvolution.dbar j f x = ∫ x, φ x • (0:ℂ) at he
  simpa only [Complex.coe_smul,smul_zero,integral_zero] using he

theorem SmoothSolution.weak (hs : SmoothSolution D f) (hD : IsOpen D) :
    WeakSolution D f :=
  ⟨continuous_local hD hs.1.continuousOn, fun j ↦
    (weak_classical hD hs.1 j).congr hD.measurableSet EventuallyEq.rfl
      ((ae_restrict_mem hD.measurableSet).mono fun _ hx ↦ hs.2 j hx)⟩

theorem weak_iff_smooth_representative (hD : IsOpen D) :
    WeakSolution D f ↔ ∃ g, SmoothSolution D g ∧ g =ᵐ[volume.restrict D] f := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := theorem_I_8_37 hD h.1 (fun _ _ ↦ 0)
      (fun _ ↦ contDiffOn_const) h.2
    exact ⟨g,⟨hg,fun j ↦ dbar_zero_of_weak hD hg j ((h.congr hD he.symm).2 j)⟩,he⟩
  · rintro ⟨g,hg,he⟩
    exact (hg.weak hD).congr hD he

end ANNS.ChapterIII.CauchyRiemann

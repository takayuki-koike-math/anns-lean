module

public import ANNSUedaBridge.SemipositivePotential

/-! # ANNS V.2.1. Both signs of the logarithm of a holomorphic unit. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)

namespace Potential
variable {w : X → ℂ}
theorem smooth_log (hw : ContMDiffAt Iₑ 𝓘(ℂ) ∞ w x) (hne : w x ≠ 0) :
    ContMDiffAt Iᵣ 𝓘(ℝ) ∞ (fun p => logSq (w p)) x := by
  have h : ContMDiffAt Iᵣ 𝓘(ℝ,ℂ) ∞ w x := by
    rw [contMDiffAt_iff] at hw ⊢
    exact ⟨hw.1,ContDiffWithinAt.restrict_scalars ℝ hw.2⟩
  have he : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) (w x) := contDiffAt_id.norm ℝ hne
  have hl : ContDiffAt ℝ ∞ Real.log ‖w x‖ := Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hne)
  have hu := (contMDiffAt_iff_contDiffAt.mpr (hl.comp _ he)).comp x h
  exact hu.add hu

theorem log_pair (ho : IsOpen U) (hw : ContMDiffOn Iₑ 𝓘(ℂ) ∞ w U)
    (hn : ∀ y ∈ U, w y ≠ 0) :
    Potential E U (fun y => logSq (w y)) ∧ Potential E U (fun y => -logSq (w y)) := by
  have h : ContMDiffOn Iᵣ 𝓘(ℝ) ∞ (fun y => logSq (w y)) U := fun y hy =>
    (smooth_log (hw.contMDiffAt (ho.mem_nhds hy)) (hn y hy)).contMDiffWithinAt
  refine ⟨⟨h,?_⟩,h.neg,on_correction ho hw hn⟩
  apply on_harmonic (u := fun y => logSq (w y)) h.continuousOn
  intro d z hz hd
  have hf := ((hw.contMDiffAt (ho.mem_nhds hz)).comp z hd).contDiffAt
  have ha : AnalyticAt ℂ (w ∘ d) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hh := ha.harmonicAt_log_norm (hn _ hz)
  exact hh.add hh

end Potential

theorem Divisor.log_pair (D : Divisor E Z J) (i : J) :
    Potential E (D.patch i \ Z) (logSq ∘ D.eqn i) ∧
      Potential E (D.patch i \ Z) (fun y => -logSq (D.eqn i y)) :=
  Potential.log_pair (D.open_diff i) ((D.hol i).mono sdiff_subset) (D.nz i)

end
end ANNS.ChapterV.DiscWeights

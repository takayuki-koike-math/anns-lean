module

public import ANNSUeda.ChapterV.DiscWeights

/-! # ANNS V.4.4–5. Harmonic correction and the positive part of a singular weight. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

open InnerProductSpace
open scoped Laplacian

theorem on_harmonic {u : X → ℝ} (hu : ContinuousOn u U)
    (hh : ∀ (d : ℂ → X) (z : ℂ), d z ∈ U → ContMDiffAt 𝓘(ℂ) Iₑ ∞ d z →
      HarmonicAt (u ∘ d) z) : On E U (Plane.ofReal u) := by
  refine ⟨Plane.upper_iff.mpr hu.upperSemicontinuousOn,?_⟩
  intro D ho d hd hm
  have h : ∀ z ∈ D,HarmonicAt (u ∘ d) z :=
    fun z hz => hh d z (hm hz) (hd.contMDiffAt (ho.mem_nhds hz))
  exact (Plane.criterion ho (fun z hz => (h z hz).1.contDiffWithinAt)).mpr
    fun z hz => (h z hz).2.self_of_nhds.ge

theorem on_zero : On E U (fun _ : X => ↑(0:ℝ)) := by
  apply on_harmonic (u := fun _ : X => 0) continuousOn_const
  intro d z _ _
  change HarmonicAt (fun _ : ℂ => (0:ℝ)) z
  exact harmonicAt_const 0

/-- Logarithm of the squared norm, used only away from the support. -/
def logSq (w : ℂ) : ℝ := Real.log ‖w‖ + Real.log ‖w‖

theorem logSq_eq (w : ℂ) : logSq w = Real.log (‖w‖ ^ 2) := by
  rw [Real.log_pow]
  simp [logSq,two_mul]

theorem logSq_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logSq (a*b) = logSq a + logSq b := by
  simp only [logSq,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  ring

theorem on_correction {w : X → ℂ} (ho : IsOpen U)
    (hw : ContMDiffOn Iₑ 𝓘(ℂ) ∞ w U) (hn : ∀ x ∈ U,w x ≠ 0) :
    On E U (fun x => ↑(-logSq (w x))) := by
  have hc := hw.continuousOn.norm.log (fun x hx => norm_ne_zero_iff.mpr (hn x hx))
  apply on_harmonic (u := fun x => -logSq (w x)) (hc.add hc).neg
  intro d z hz hd
  have hf := ((hw.contMDiffAt (ho.mem_nhds hz)).comp z hd).contDiffAt
  have ha : AnalyticAt ℂ (w ∘ d) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hh := ha.harmonicAt_log_norm (hn _ hz)
  exact (hh.add hh).neg

def positive (a : WithBot ℝ) : ℝ := (a ⊔ ↑(0:ℝ)).unbot (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0:ℝ)) le_sup_right))

theorem coe_positive (a : WithBot ℝ) : (positive a : WithBot ℝ) = a ⊔ ↑(0:ℝ) := by
  exact WithBot.coe_unbot _ _

theorem positive_nonneg (a : WithBot ℝ) : 0 ≤ positive a := by
  rw [← WithBot.coe_le_coe,coe_positive]
  exact le_sup_right

theorem On.excess {w : X → ℂ} (h : On E U f) (ho : IsOpen U)
    (hw : ContMDiffOn Iₑ 𝓘(ℂ) ∞ w U) (hn : ∀ x ∈ U,w x ≠ 0) :
    On E U (Plane.ofReal (fun x => positive (f x + ↑(-logSq (w x))))) := by
  have he : Plane.ofReal (fun x => positive (f x + ↑(-logSq (w x)))) =
      (f + fun x => (↑(-logSq (w x)) : WithBot ℝ)) ⊔ (fun _ => ↑(0:ℝ)) :=
    funext fun x => coe_positive _
  rw [he]
  exact (h.add (on_correction ho hw hn)).sup on_zero

end DiscWeights

end
end ANNS.ChapterV

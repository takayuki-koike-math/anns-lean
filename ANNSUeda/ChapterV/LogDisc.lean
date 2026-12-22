module

public import ANNSUeda.ChapterV.DiscSigns

/-! # ANNS V.4.3. The two harmonic signs and divergence of minus log norm. -/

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

open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic
open Metric MeasureTheory
open scoped Laplacian
namespace Disc
variable {D : Set ℂ} {f g : ℂ → ℝ} {z : ℂ}

open InnerProductSpace

def logarithm (z : ℂ) : ℝ := -Real.log ‖z‖

theorem punctured_zero : punctured ({0} : Set ℂ) = 𝓝[≠] 0 := by
  rw [punctured,nhdsSet_singleton]
  rfl

theorem approaches : NeBot (punctured ({0} : Set ℂ)) := by
  rw [punctured_zero]
  infer_instance

theorem logarithm_tends : Diverges {0} logarithm := by
  rw [Diverges,punctured_zero]
  have ht := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  apply Filter.tendsto_atTop.mpr
  intro m
  filter_upwards [ht.eventually (eventually_le_atBot (-m))] with z hz
  change Real.log ‖z‖ ≤ -m at hz
  change m ≤ -Real.log ‖z‖
  linarith

theorem harmonic_log {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
  (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz

theorem harmonic_sub (h : ∀ z : ℂ,z ≠ 0 → HarmonicAt f z) : SubGerm {0} f := by
  have ho : IsOpen (univ \ ({0} : Set ℂ)) := isOpen_univ.sdiff isClosed_singleton
  refine ⟨univ,isOpen_univ,subset_univ _,(Plane.criterion ho ?_).mpr ?_⟩
  · exact fun z hz => (h z hz.2).1.contDiffWithinAt
  · exact fun z hz => (h z hz.2).2.self_of_nhds.ge

theorem logarithm_both : SubGerm {0} logarithm ∧ SubGerm {0} (-logarithm) := by
  constructor
  · exact harmonic_sub (fun _ hz => (harmonic_log hz).neg)
  · have he : -logarithm = fun z : ℂ => Real.log ‖z‖ := by ext z; simp [logarithm]
    rw [he]
    exact harmonic_sub (fun _ hz => harmonic_log hz)

end Disc

end
end ANNS.ChapterV

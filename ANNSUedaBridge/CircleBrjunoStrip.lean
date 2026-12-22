module

public import ANNSUedaBridge.CircleBrjunoGeometric
public import ANNSUedaBridge.CylinderFourier

/-! # ANNS III.3.11. Analytic functions in the coordinate of turns. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}

/-- We take the period to be one horizontal unit. -/
def band (r : ℝ) : Set ℂ := {z | |z.im| ≤ r}

theorem band_mono (h : r ≤ s) : band r ⊆ band s := fun _ hz =>
  (show _ ≤ r from hz).trans h

theorem real_mem (h : 0 ≤ r) (x : ℝ) : (x : ℂ) ∈ band r := by
  simp [band,h]

theorem shifted (hz : z ∈ band r) (x : ℝ) : z+x ∈ band r := by
  simpa [band] using hz

theorem succ (hz : z ∈ band r) : z+1 ∈ band r := by simpa using shifted hz 1

theorem flip_mem (hz : z ∈ band r) : conj z ∈ band r := by simpa [band] using hz

theorem buffer (hz : z ∈ band s) (h : s+d ≤ r) : closedBall z d ⊆ band r := by
  intro w hw
  change |w.im| ≤ r
  rw [mem_closedBall,dist_eq_norm] at hw
  change |z.im| ≤ s at hz
  have a := (abs_im_le_norm (w-z)).trans hw
  rw [sub_im] at a
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,
    (abs_le.mp a).1,(abs_le.mp a).2])

structure Signal (F : ℂ → ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ F (band r)
  period : ∀ z ∈ band r, F (z+1) = F z
  bound : ∀ z ∈ band r, ‖F z‖ ≤ M

theorem Signal.nonneg (h : Signal F r M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound _ (real_mem h.pos.le 0))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics

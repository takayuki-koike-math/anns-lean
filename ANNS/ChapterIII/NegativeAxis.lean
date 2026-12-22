module

public import ANNS.ChapterIII.PositiveBoundaryPlane

/-! # ANNS III.2.148. The coordinate discs in a negative eigenvector direction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

open OneOne

/-- In normal coordinates this is (0, …, z, …, 0, it). -/
def axis (i : Fin m) (z : ℂ) (t : ℝ) := assemble m ((z • e i,0),t)

theorem axis_cast (i j : Fin m) (z : ℂ) (t : ℝ) :
    axis i z t j.castSucc = if j = i then z else 0 := by
  rw [axis,assemble_cast]
  by_cases h : j = i <;> simp [e,h]

theorem axis_last (i : Fin m) (z : ℂ) (t : ℝ) :
    axis i z t (Fin.last m) = Complex.I * (t : ℂ) := by
  rw [axis,assemble_last]
  simp [mul_comm]

theorem axis_zero (i : Fin m) : axis i 0 0 = 0 := by rw [axis,zero_smul]; exact map_zero _

theorem axis_continuous (i : Fin m) : Continuous (fun p : ℂ × ℝ => axis i p.1 p.2) :=
  (assemble m).continuous.comp (((continuous_fst.smul continuous_const).prodMk
    continuous_const).prodMk continuous_snd)

theorem axis_analytic (i : Fin m) (z : ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun w => axis i w t) z := by
  apply AnalyticAt.pi
  intro j
  induction j using Fin.lastCases with
  | last => simp only [axis_last]; exact analyticAt_const
  | cast j =>
    by_cases h : j = i
    · simp only [axis_cast,ite_eq_left h]; exact analyticAt_id
    · simp only [axis_cast,ite_eq_right h]; exact analyticAt_const

theorem axis_model (r : Fin m → ℝ) (i : Fin m) (z : ℂ) (t : ℝ) :
    model r (base m (axis i z t)) = r i * ‖z‖^2 := by
  rw [axis,base_assemble]
  rw [model,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ h
    simp [e,h]
  · simp

theorem axis_size (i : Fin m) (z : ℂ) (t : ℝ) :
    sizeSq (base m (axis i z t)) = ‖z‖^2 := by
  rw [axis,base_assemble]
  rw [sizeSq,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ h
    simp [e,h]
  · simp

theorem Chart.negative (a : Chart Ω ρ x r) {i : Fin m} (k : r i < 0) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 (0,0), axis i p.1 p.2 ∈ a.phi.source ∧
      (0 ≤ p.2 → p.1 ≠ 0 ∨ 0 < p.2 → a.phi (axis i p.1 p.2) ∈ Ω) := by
  have t : Tendsto (fun p : ℂ × ℝ => axis i p.1 p.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [axis_zero] using (axis_continuous i).tendsto (0,0)
  have e : 0 < -r i/2 := by linarith
  filter_upwards [t.eventually (a.phi.open_source.eventually_mem a.source),
    t.eventually a.side,t.eventually (a.small_error e)] with p hp b d
  refine ⟨hp,fun u j => b.mpr ?_⟩
  rw [graphHeight,axis_model,show height m (axis i p.1 p.2) = p.2 from height_assemble _]
  rw [axis_size] at d
  rcases j with y|y
  · linarith [(abs_le.mp d).2,mul_neg_of_neg_of_pos k (sq_pos_of_pos (norm_pos_iff.mpr y))]
  · linarith [(abs_le.mp d).2,mul_nonpos_of_nonpos_of_nonneg k.le (sq_nonneg ‖p.1‖)]

end ANNS.ChapterIII.Cartan.Boundary.Supporting



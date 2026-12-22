module

public import ANNS.ChapterIII.NegativePlaneJet

/-! # ANNS §2.10. A quadratic holomorphic disc in a negative Levi direction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

/-- A holomorphic quadratic correction in a complex normal direction
    has the prescribed real part to order two. -/
theorem Side.correct_normal (a : Side Ω ρ x) (u : H n) (c : ℂ) (t : 0 < ε) :
    ∃ F : ℂ → H n, AnalyticAt ℂ F 0 ∧ F 0 = x ∧
      ∀ᶠ w in 𝓝 0, ρ (F w) ≤ ρ (line x u w) + (c * w^2).re + ε * ‖w‖^2 := by
  obtain ⟨b,d⟩ := a.normal
  let G := line x u
  let F := fun w : ℂ => G w + (c * w^2) • b
  have i : G 0 = x := by simp [G,line]
  have j : F 0 = x := by simp [F,i]
  have k : AnalyticAt ℂ G 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have l : AnalyticAt ℂ F 0 :=
    k.add ((analyticAt_const.mul (analyticAt_id.pow 2)).smul analyticAt_const)
  have m : Tendsto (fun w => (F w,G w)) (𝓝 0) (𝓝 (x,x)) := by
    simpa only [i,j] using l.continuousAt.tendsto.prodMk_nhds k.continuousAt.tendsto
  let δ := ε / (‖c‖ * ‖b‖ + 1)
  have v : 0 < δ := by unfold δ; positivity
  have e : δ * (‖c‖ * ‖b‖) ≤ ε := by
    have h : δ * (‖c‖ * ‖b‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨F,l,j,?_⟩
  filter_upwards [m.eventually (a.difference_estimate v)] with w hw
  have h := (abs_le.mp hw).2
  have r : F w - G w = (c * w^2) • b := add_sub_cancel_left _ _
  simp only [r,d,norm_smul,norm_mul,norm_pow] at h
  change ρ (F w) ≤ ρ (G w) + (c * w^2).re + ε * ‖w‖^2
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg ‖w‖)]

theorem Side.negative_disc (a : Side Ω ρ x) (j : ¬Semipositive ρ x) :
    ∃ (F : ℂ → H n) (ε : ℝ), AnalyticAt ℂ F 0 ∧ F 0 = x ∧ 0 < ε ∧
      ∀ᶠ w in 𝓝 0, ρ (F w) ≤ -ε * ‖w‖^2 := by
  unfold Semipositive at j
  obtain ⟨u,k,y⟩ := (not_forall.mp j).imp (fun _ => not_forall.mp)
  rw [tangent_laplacian a.smooth,Complex.zero_le_real,le_div_iff₀ (by norm_num),zero_mul] at y
  have i : line x u 0 = x := by simp [line]
  have b : ContDiffAt ℝ 2 ρ (line x u 0) := by rw [i]; exact a.smooth
  have e : (ρ ∘ line x u) 0 = 0 := by rw [Function.comp_apply,i]; exact a.defines.zero
  obtain ⟨c,ε,t,h⟩ := negative_correction (b.comp 0 (line_real x u 0)) e
    (tangent_derivative a.smooth k) (lt_of_not_ge y)
  obtain ⟨F,f,g,q⟩ := a.correct_normal u c (half_pos t)
  refine ⟨F,ε/2,f,g,half_pos t,?_⟩
  filter_upwards [q,h] with w hw hw'
  simp only [Function.comp_apply] at hw'
  linarith

end ANNS.ChapterIII.Cartan.Boundary

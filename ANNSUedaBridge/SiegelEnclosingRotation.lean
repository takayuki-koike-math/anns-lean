module

public import ANNSUedaBridge.SiegelEnclosingMultiplier

/-! # ANNS III.3.24. The Riemann parameter is a conjugacy on the entire disc. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
open ANNS.ChapterIII
theorem disk_conjugacy (a : Ambient f μ U) (l : V ⊆ U)
    (v : (0:ℂ) ∈ V) (t : MapsTo f V V)
    (w : Biholomorphic g h V (ball 0 1)) (e : g 0 = 0) :
    ∀ x ∈ ball (0:ℂ) 1, f (h x) = h (μ*x) := by
  obtain ⟨p,m⟩ := disk_model a l t w
  obtain ⟨q,b⟩ := disk_multiplier a w e v
  intro x u
  have d : g (f (h x)) = μ*x := disk_rotation p m q b a.unit u
  rw [← d,w.left (t (w.invMap u))]

theorem disk_coordinate (a : Ambient f μ U) (l : V ⊆ U)
    (v : (0:ℂ) ∈ V) (t : MapsTo f V V)
    (w : Biholomorphic g h V (ball 0 1)) (e : g 0 = 0) :
    Coordinate f μ U h 1 ∧ region h 1 = V := by
  have d := disk_conjugacy a l v t w e
  have o : WithDerivative f μ (deriv h 0) h :=
    ⟨w.backward _ (mem_ball_self zero_lt_one),disk_center w e v,rfl,disk_derivative w,
    by filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with x t using d x t⟩
  refine ⟨⟨zero_lt_one,o,?_,?_⟩,?_⟩
  · rw [← ENNReal.ofReal_one,eball_ofReal]
    exact w.backward
  · rw [← ENNReal.ofReal_one,eball_ofReal]
    exact fun _ u => l (w.invMap u)
  rw [region,← ENNReal.ofReal_one,eball_ofReal]
  exact w.symm.bijOn.image_eq
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics

module

public import ANNSUedaBridge.SmoothApproximation

/-! # ANNS III.3.11. Removing the perturbation hypothesis from the circle counterexample. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}

variable {i l : ℕ}

open scoped ContDiff
variable {d e : Data} {ε : ℝ}

/-- The part of [ABC] used in ANNS III.3.11. -/
theorem perturbation : Perturbation := by
  intro α h _ _ l r hr a ε he
  obtain ⟨t,ht,u⟩ := larger_disk l hr a
  obtain ⟨β,_,_,v,_,p,b,y,c,d,e,_⟩ := exact_smooth u hr ht he
  refine ⟨β,evaluate β,normal β,v,p,b,y,c,d,fun x => ?_⟩
  apply le_of_lt
  exact e _ (mem_closedBall_zero_iff.mpr (scale_rim hr (turn_mem x)).le)

end Stability

open Welding SmallCycles

/-- Smooth, non-analytic conjugacy for a real analytic circle diffeomorphism.
All geometric and approximation inputs have been discharged. -/
theorem remark_3_11_smooth :
    ∃ (θ : ℝ) (g k : Circle ≃ₜ Circle), Irrational θ ∧
      HolomorphicTrace g ∧ HolomorphicTrace g.symm ∧
      SmoothTrace k ∧ SmoothTrace k.symm ∧
      (∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z)) ∧
      ∀ H : Circle → Circle, (∀ z, g (H z) = H (Circle.exp (2*Real.pi*θ) * z)) →
        ¬ HolomorphicTrace H :=
  remark_3_11_of_perturbation Stability.perturbation

end
end ANNS.ChapterIII.Dynamics

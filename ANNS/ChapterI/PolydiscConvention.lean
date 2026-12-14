module

public import ANNS.ChapterI.SimplexStandardCoordinates
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS I.7.8 — Δⁿ and the simplex have separate Lean names
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.Conventions

def unitPolydisc (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i‖ < 1}

theorem polydisc_eq_ball (n : ℕ) :
    unitPolydisc n = Metric.ball (0 : Fin n → ℂ) 1 := by
  ext z
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  rfl

theorem polydisc_open (n : ℕ) : IsOpen (unitPolydisc n) := by
  rw [polydisc_eq_ball]
  exact Metric.isOpen_ball

abbrev standardSimplex (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

def simplex_coordinates (n : ℕ) :
    SimplexCurrents.simplex n ≃ₜ standardSimplex n := SimplexCurrents.standardHomeomorph n

end ANNS.Conventions

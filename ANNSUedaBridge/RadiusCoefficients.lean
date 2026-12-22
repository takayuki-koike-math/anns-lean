module

public import ANNSUedaBridge.RadiusExact

/-! # ANNS III.3.11. The unique normalized formal linearizer on a positive radius locus. -/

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


def factors (α : ℝ) := coefficients (poly α).coeff (rot α)

theorem nonresonance (h : Irrational α) : Nonresonant (rot α) :=
  ⟨unit_ne (rot_norm α),(irrational_iff α).mpr h⟩

theorem factors_graph (h : Irrational α) : (α,factors α) ∈ graph :=
  recursion _ (nonresonance h)

theorem Disc.factors_eq (a : Disc α r h) (v : HasFPowerSeriesAt h p 0) :
    p.coeff = factors α :=
  Recursion.unique (nonresonance a.irrational)
    ((analytic_iff (polynomial α) (Quadratic.zero α) (Quadratic.first α) v).mp a.lin)
    (factors_graph a.irrational)

theorem Available.box (a : Available α r) : factors α ∈ Stability.box r := by
  obtain ⟨h,u⟩ := a
  obtain ⟨p,hp⟩ := u.lin.analytic
  rw [← u.factors_eq hp]
  exact (mem_box u.pos).mpr (u.coeff hp)

theorem Available.pos (a : Available α r) : 0 < r := a.choose_spec.pos

theorem Available.estimate (a : Available α r) (j : ℕ) : ‖factors α j‖ * r ^ j ≤ 2 :=
  (mem_box a.pos).mp a.box j

def normal (α : ℝ) := expansion (factors α)

theorem Available.radius (a : Available α r) :
    ENNReal.ofReal r ≤ (normal α).radius := box_radius a.pos a.box

theorem Available.canonical (a : Available α r) : Disc α r (normal α).sum :=
  disc_of_radius (factors_graph a.irrational) a.pos a.radius

end Stability
end
end ANNS.ChapterIII.Dynamics

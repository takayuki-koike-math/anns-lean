module

public import ANNSUedaBridge.BrjunoDisc
public import ANNSUedaBridge.SchroederFormalInverse

/-! # ANNS III.3.14. Normalized formal linearizers, before any question of convergence. -/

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
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open scoped ENNReal
variable {θ A r : ℝ} {d j n : ℕ} {μ : ℂ} {p q t : Series} {b : ℕ → ℂ}
  {f g h : ℂ → ℂ} {P : Polynomial ℂ} {H : Germ}
/-- The normalized solution of the formal equation used before (253). -/
structure FormalCoordinate (p : Series) (μ : ℂ) (q : Series) : Prop where
  zero : q.coeff 0 = 0
  one : q.coeff 1 = 1
  equation : p.comp q = q.compContinuousLinearMap (dilation μ)

theorem formal_coordinate_unique (b : Nonresonant μ) (z : p.coeff 0 = 0)
    (e : p.coeff 1 = μ) : ∃! q, FormalCoordinate p μ q := by
  obtain ⟨q,⟨h,k,u⟩,t⟩ := formal_unique b z e
  exact ⟨q,⟨h,k,u⟩,fun _ w => t _ ⟨w.zero,w.one,w.equation⟩⟩

theorem FormalCoordinate.recurrence (a : FormalCoordinate p μ q)
    (z : p.coeff 0 = 0) (e : p.coeff 1 = μ) : Recursion p.coeff μ q.coeff :=
  (equation_iff z e a.zero a.one).mp a.equation

theorem FormalCoordinate.coefficients_eq (a : FormalCoordinate p μ q) (b : Nonresonant μ)
    (z : p.coeff 0 = 0) (e : p.coeff 1 = μ) :
    q.coeff = coefficients p.coeff μ :=
  Recursion.unique b (a.recurrence z e) (recursion _ b)
end Schroeder
end
end ANNS.ChapterIII.Dynamics

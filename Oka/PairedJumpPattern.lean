module

public import Oka.PairedJumpDifference

/-! Uniqueness and size of the jumps; any nonzero jump increases two neighbouring dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector
variable {v w g g' : ℕ → ℕ} {m : ℕ} (a : Pattern v w g)

def shift (g : ℕ → ℕ) := fun i => g (i+1)

include a

theorem Pattern.unique (b : Pattern v w g') : g = g' := by
  funext i
  induction i with
  | zero => exact a.initial.trans b.initial.symm
  | succ i ih =>
    have t := a.eq i
    have s := b.eq i
    omega

theorem Pattern.le : w ≤ v := by
  intro i
  change w i ≤ v i
  have t := a.eq i
  omega

theorem Pattern.bound (e : Ends v m) : Ends g m ∧ Ends (shift g) m := by
  suffices h : ∀ i ≥ m, g i = 0 ∧ g (i+1) = 0 from
    ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩
  intro i hi
  have t := a.eq i
  have u := e i hi
  omega

theorem Pattern.eq_iff : w = v ↔ ∀ i, g (i+1) = 0 := by
  constructor
  · rintro rfl i
    have t := a.eq i
    omega
  intro z
  funext i
  have y : g i = 0 := by
    cases i with
    | zero => exact a.initial
    | succ n => exact z n
  rw [a.eq i,y,z,add_zero,add_zero]

theorem Pattern.pair (h : w ≠ v) : ∃ i, w i < v i ∧ w (i+1) < v (i+1) := by
  obtain ⟨i,k⟩ := not_forall.mp (mt a.eq_iff.mpr h)
  have t := a.eq i
  have u := a.eq (i+1)
  exact ⟨i,by omega,by omega⟩
end Oka.Grauert.PairedJump

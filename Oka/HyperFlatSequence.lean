module

public import Oka.HyperFlatQuotient

/-! Flatness of all three families of quotients in a long exact sequence, by descent from arbitrarily high vanishing stalks in the middle family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
open Hyper.Exchange ComposableArrows
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y Z : AnalyticSpace}
variable {S : Exchange.Row (SheafOfModules.{0} Y.R)} {y : Y}

structure FlatSequenceAt (S : Exchange.Row (SheafOfModules.{0} Y.R)) (y : Y) : Prop where
  left : ∀ n, FlatAt Y.T Y.scalars (S.a n) y
  middle : ∀ n, FlatAt Y.T Y.scalars (S.b n) y
  right : ∀ n, FlatAt Y.T Y.scalars (S.c n) y
  high : ∀ n : ℤ, ∃ m, n ≤ m ∧ Subsingleton (G Y.scalars (S.b m) y)

variable (t : S.Exact) (h : FlatSequenceAt S y)
include t h

theorem FlatSequenceAt.f (n : ℤ) : FlatAt Y.T Y.scalars (cokernel (S.f n)) y := by
  obtain ⟨N,le,u⟩ := h.high n
  suffices ∀ m, m ≤ N → FlatAt Y.T Y.scalars (cokernel (S.f m)) y from this n le
  intro m
  induction m using Int.inductionOn' (b := N) with
  | zero => exact fun _ => flat_start _ u
  | succ i hi _ => omega
  | pred i hi e =>
    intro _
    have d := previous_flat (t.left (i-1) i (by omega)) (h.middle i) (e hi)
    have g := previous_flat (t.right (i-1) i (by omega)) (h.left i) d
    exact previous_flat (t.middle (i-1)) (h.right _) g

theorem FlatSequenceAt.δ (n m : ℤ) (e : n+1=m) :
    FlatAt Y.T Y.scalars (cokernel (S.δ n m e)) y :=
  previous_flat (t.left n m e) (h.middle m) (h.f t m)

theorem FlatSequenceAt.g (n : ℤ) : FlatAt Y.T Y.scalars (cokernel (S.g n)) y :=
  previous_flat (t.right n (n+1) rfl) (h.left _) (h.δ t _ _ rfl)
end Oka.Grauert.AnalyticSpace.Cohomology

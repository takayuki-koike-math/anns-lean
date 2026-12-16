module

public import Oka.ParameterComparison

/-! One-parameter base change. A short exact sequence with the canonical comparison and torsion in the next degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)


variable (h : Regular u M z)

def connecting : image u (fibre u M z) q ⟶ image u M (q+1) :=
  (longExact (direct u.σ) (exact_row u M z h)).connecting q

include h in
theorem left_exact : ExactPair (times D (image u M q) z) (res u M z q) := by
  rw [← derived_times]
  exact (longExact (direct u.σ) (exact_row u M z h)).middle q

theorem middle_exact : ExactPair (res u M z q) (connecting u M z q h) :=
  (longExact (direct u.σ) (exact_row u M z h)).last q

theorem right_exact : ExactPair (connecting u M z q h) (times D (image u M (q+1)) z) := by
  rw [← derived_times]
  exact (longExact (direct u.σ) (exact_row u M z h)).first q

def obstruction : image u (fibre u M z) q ⟶ ann D (image u M (q+1)) z :=
  (right_exact u M z q h).lift

theorem comparison_obstruction :
    comparison u M z q ≫ obstruction u M z q h = 0 :=
  (ExactPair.window (left_exact u M z q h) (middle_exact u M z q h)
    (right_exact u M z q h)).zero

abbrev sequence :=
  ShortComplex.mk (comparison u M z q) (obstruction u M z q h)
    (comparison_obstruction u M z q h)

theorem shortExact : (sequence u M z q h).ShortExact :=
  ExactPair.shortExact (left_exact u M z q h) (middle_exact u M z q h)
    (right_exact u M z q h)

include h in
theorem comparison_iff :
    IsIso (comparison u M z q) ↔ Mono (times D (image u M (q+1)) z) :=
  ExactPair.comparison_iff (left_exact u M z q h) (middle_exact u M z q h)
    (right_exact u M z q h)

end Oka.Grauert.Parameter

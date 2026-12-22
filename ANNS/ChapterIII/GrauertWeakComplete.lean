module

public import ANNS.ChapterIII.GrauertWeakCore

public import ANNS.ChapterIII.GrauertProper
public import ANNS.ChapterIII.GrauertNonStein
public import ANNS.ChapterIII.CompactQComplete

/-! # ANNS III.2.190. Weak 1-completeness without holomorphic convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Plurisubharmonic Plurisubharmonic.Chain Jet
variable {z : H 2}

open QConvexity ComplexGeometry.AnalyticGeometry

theorem counterexample (i : Irrational θ) (p : a < b) (j : b ≤ a+1) :
    QComplete (example_2_31_i (manifold θ a b)) .weak 1 ∧
      ¬ HolomorphicallyConvex (space θ a b) ∧ ¬ SteinSpace (space θ a b) ∧
      ¬ QComplete (example_2_31_i (manifold θ a b)) .strong 1 :=
  ⟨weak θ p j,not_convex i p j,not_stein i p j,fun h =>
    not_stein i p j ((strong_one_stein _).mp h)⟩

theorem complement (i : Irrational θ) :
    QComplete (example_2_31_i (manifold θ 0 1)) .weak 1 ∧
      ¬ HolomorphicallyConvex (space θ 0 1) ∧ ¬ SteinSpace (space θ 0 1) ∧
      ¬ QComplete (example_2_31_i (manifold θ 0 1)) .strong 1 :=
  counterexample i zero_lt_one (by norm_num)

end ANNS.ChapterIII.GrauertTorus


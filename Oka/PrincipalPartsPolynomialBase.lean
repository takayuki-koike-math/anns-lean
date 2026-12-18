module

public import Oka.PrincipalPartsPolynomialFibres

/-! Compatibility with arbitrary base change of the simultaneous degree and multiplicity conditions and jumps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable {M : SheafOfModules.{0} X.R} {w : W} {n k : ℕ}
variable (u : IsPullback j g f i) (m : Coherent X.R M)
include u m

theorem large_pull (d r : ℕ) :
    largeOn g ((pull j).obj M) d r = j.base ⁻¹' largeOn f M d r :=
  source_pull u m (fun b => toLex (d,r) ≤ degreePair b)

theorem large_jump_pull (d r n : ℕ) :
    jumpOn g (largeOn g ((pull j).obj M) d r) n =
      i.base ⁻¹' jumpOn f (largeOn f M d r) n := by
  rw [large_pull u m,jumpOn_pull u (large_analytic f m d r)]

theorem large_dimension_pull (d r : ℕ) (w : W) :
    AnalyticDimension.localDim W.A
      (largeOn g ((pull j).obj M) d r ∩ Fiber g.base (g.base w)) w =
    AnalyticDimension.localDim X.A
      (largeOn f M d r ∩ Fiber f.base (f.base (j.base w))) (j.base w) := by
  rw [large_pull u m]
  exact cartesian_dimension u (large_analytic f m d r) w
end Oka.Grauert.AnalyticSpace.PrincipalParts

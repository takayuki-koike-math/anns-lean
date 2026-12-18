module

public import Oka.PrincipalPartsShort
public import Oka.FibreDimensionCartesian
public import Oka.AnalyticSpaceSupportPull

/-! The full fibre stalk length on the source has analytic upper levels. Failure of all finite bounds detects positive fibre dimension on the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

open AnalyticDimension

def FibreShort (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (x : X) (n : ℕ) : Prop :=
  Short ((pull (closedFibre f (f.base x)).inclusion).obj M)
    (onFibre f (f.base x) x rfl) n

theorem fibre_short_iff (f : X ⟶ Y) (m : Coherent X.R M) :
    FibreShort f M x n ↔ relativeLength f M x n ≤ n :=
  short_iff (coherent_pull _ m)

theorem fibre_long (f : X ⟶ Y) (m : Coherent X.R M) (n : ℕ) :
    AnalyticSubset X.A {x | ¬ FibreShort f M x n} := by
  have e : {x | ¬ FibreShort f M x n} = {x | n+1 ≤ relativeLength f M x n} := by
    ext x
    simp only [mem_ofPred_eq,fibre_short_iff f m,not_le]
    rfl
  rw [e]
  exact relative_jump f m _ _

theorem dimension_cut (u : IsPullback a g f (pointIn (f.base x))) (l : a.base z = x)
    (m : Coherent X.R M) :
    localDim U.A (moduleSupport ((pull a).obj M)) z =
      localDim X.A (moduleSupport M ∩ fibreSet f x) x := by
  have t := cartesian_dimension u (support_analytic_thickening X.T X.atlas m) z
  have e : fibreSet g z = Set.univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [e,inter_univ,l] at t
  rw [support_pull a m.1]
  exact t

theorem short_exists (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    (∃ n, FibreShort f M x n) ↔ localDim X.A (moduleSupport M ∩ fibreSet f x) x ≤ 0 := by
  rw [← dimension_cut (z := onFibre f (f.base x) x rfl) (fibre_isPullback f (f.base x)) rfl m,
    ← DiscreteSupport.finite_iff (coherent_pull _ m)]
  exact ⟨fun ⟨_,t⟩ => t.1,fun t => ⟨_,t,le_rfl⟩⟩

theorem positive (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    0 < localDim X.A (moduleSupport M ∩ fibreSet f x) x ↔
      ∀ n, n < relativeLength f M x n := by
  rw [← not_le,← short_exists f m x,not_exists]
  simp only [fibre_short_iff f m,not_le]
end Oka.Grauert.AnalyticSpace.PrincipalParts

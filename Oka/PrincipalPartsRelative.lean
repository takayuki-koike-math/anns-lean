module

public import Oka.PrincipalPartsDiagonal
public import Oka.ForsterFibrePrescription

/-! Relative principal parts and analytic upper levels of fibre Hilbert--Samuel functions in an arbitrary holomorphic family. -/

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

def parts (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (n : ℕ) :=
  family (FibreProduct.pair_left f f (𝟙 X) (𝟙 X) rfl) ((pull (FibreProduct.right f f)).obj M) n

theorem coherent (f : X ⟶ Y) (m : Coherent X.R M) (n : ℕ) :
    Coherent X.R (parts f M n) :=
  family_coherent _ (coherent_pull _ m) n

theorem parts_length (u : IsPullback a g f (pointIn (f.base x))) (h : a.base z = x)
    (m : Coherent X.R M) (n : ℕ) :
    Forster.number (parts f M n) x =
      LocalRank.lengthAt U.T U.scalars ((pull a).obj M) z (n+1) :=
  diagonal_length (FibreProduct.square f f) (FibreProduct.pair_left f f (𝟙 X) (𝟙 X) rfl)
    (FibreProduct.pair_right f f (𝟙 X) (𝟙 X) rfl) u h m n

def relativeLength (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (x : X) (n : ℕ) :=
  let F := closedFibre f (f.base x)
  LocalRank.lengthAt F.space.T F.space.scalars ((pull F.inclusion).obj M)
    (onFibre f (f.base x) x rfl) (n+1)

theorem relative_eq (f : X ⟶ Y) (m : Coherent X.R M) (x : X) (n : ℕ) :
    Forster.number (parts f M n) x = relativeLength f M x n :=
  parts_length (z := onFibre f (f.base x) x rfl) (fibre_isPullback f (f.base x)) rfl m n

theorem relative_jump (f : X ⟶ Y) (m : Coherent X.R M) (n k : ℕ) :
    AnalyticSubset X.A {x | k ≤ relativeLength f M x n} := by
  have h := Forster.rank_analytic (coherent f m n) k
  simpa only [Forster.rankLocus,relative_eq f m] using h
end Oka.Grauert.AnalyticSpace.PrincipalParts

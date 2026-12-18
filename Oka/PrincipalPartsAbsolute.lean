module

public import Oka.PrincipalPartsRelative

/-! The absolute Hilbert--Samuel function of every coherent sheaf on a possibly nonreduced analytic space has analytic upper levels. -/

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

abbrev jets (M : SheafOfModules.{0} X.R) (n : ℕ) := parts (toPoint X) M n

theorem jets_coherent (m : Coherent X.R M) (n : ℕ) : Coherent X.R (jets M n) :=
  coherent (toPoint X) m n

theorem number (m : Coherent X.R M) (x : X) (n : ℕ) :
    Forster.number (jets M n) x = LocalRank.lengthAt X.T X.scalars M x (n+1) := by
  have u : IsPullback (𝟙 X) (toPoint X) (toPoint X) (pointIn ((toPoint X).base x)) := by
    rw [toPoint_unique (pointIn ((toPoint X).base x)) (𝟙 pt)]
    exact IsPullback.of_id_fst
  exact (parts_length (x := x) (z := x) u rfl m n).trans
    (length_iso ((pullIdentity X).app M) x n)

theorem jet_jump (m : Coherent X.R M) (n k : ℕ) :
    AnalyticSubset X.A {x | k ≤ LocalRank.lengthAt X.T X.scalars M x (n+1)} := by
  have h := Forster.rank_analytic (jets_coherent m n) k
  simpa only [Forster.rankLocus,number m] using h
end Oka.Grauert.AnalyticSpace.PrincipalParts

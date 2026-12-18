module

public import Oka.PrincipalPartsFibre
public import Oka.AnalyticSpacePasteIdentity

/-! The coherent finite image of a section neighbourhood represents the jet lengths of the fibre sheaves. -/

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

abbrev family (e : s ≫ p = 𝟙 X) (N : SheafOfModules.{0} W.R) (n : ℕ) :=
  directCut p (FibreDimension.neighbourhood (sectionIdeal e) n) N

theorem family_coherent (e : s ≫ p = 𝟙 X) (m : Coherent W.R N) (n : ℕ) :
    Coherent X.R (family e N n) :=
  AnalyticSpace.grauert _ ((finite_section e).restrict n).1 (coherent_pull _ m) 0

theorem family_length (e : s ≫ p = 𝟙 X) (sq : IsPullback j g p (pointIn x))
    (l : j.base z = s.base x) (m : Coherent W.R N) (n : ℕ) :
    Forster.number (family e N n) x =
      LocalRank.lengthAt U.T U.scalars ((pull j).obj N) z (n+1) := by
  have h := (finite_section e).restrict n
  have a := (finite_equiv (FibreDimension.neighbourhood (sectionIdeal e) n) sq
    h.1 h.2 m).finrank_eq
  rw [thick_pull e sq l n] at a
  exact a.trans (jet_length z _ n)

theorem length_iso (e : M ≅ L) (x : X) (n : ℕ) :
    LocalRank.lengthAt X.T X.scalars M x (n+1) =
      LocalRank.lengthAt X.T X.scalars L x (n+1) := by
  rw [← jet_length,← jet_length]
  exact (cutIso _ (thickPoint x n) e).finrank_eq

theorem length_pull (a : U ⟶ X) (w : j ≫ q = a) (M : SheafOfModules.{0} X.R)
    (z : U) (n : ℕ) :
    LocalRank.lengthAt U.T U.scalars ((pull j).obj ((pull q).obj M)) z (n+1) =
      LocalRank.lengthAt U.T U.scalars ((pull a).obj M) z (n+1) :=
  length_iso ((pullCompose q j M).symm ≪≫
    eqToIso (congrArg (fun t => (pull t).obj M) w)) z n
end Oka.Grauert.AnalyticSpace.PrincipalParts

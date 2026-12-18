module

public import Oka.PrincipalPartsSection
public import Oka.AnalyticSpaceCohomologyFunctions
public import Oka.AnalyticJetLength

/-! The actual jet space of a sheaf is H⁰ of its restriction to the corresponding punctual thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

variable (M) (x) (n)

abbrev cut (P : ClosedIdeal X) (M : SheafOfModules.{0} X.R) :=
  Cohomology.H P.space ((pull P.inclusion).obj M) 0

def cutIso (P : ClosedIdeal X) (e : M ≅ L) :
    ↥(cut P M) ≃ₗ[ℂ] ↥(cut P L) :=
  Cohomology.coefficientEquiv P.space 0 ((pull P.inclusion).mapIso e)

theorem kernel :
    (truncate x n M).ker = LocalRank.powers X.T X.scalars M x (n+1) := by
  ext v
  exact truncate_kernel x n M v

def jetStalk :
    LocalRank.jet X.T X.scalars M x (n+1) ≃ₗ[ℂ]
      G (thickPoint x n).space.scalars ((pull (thickPoint x n).inclusion).obj M) (centre x n) :=
  (Submodule.quotEquivOfEq _ _ (kernel (M := M) (x := x) (n := n)).symm).trans
    ((truncate x n M).quotKerEquivOfSurjective (truncate_onto x n M))

def singleSections [Subsingleton X] : G X.scalars M x ≃ₗ[ℂ] ↥(Cohomology.H X M 0) := by
  let t : PointSupported x M := fun a _ => Subsingleton.elim a x
  exact (sectionsEquiv X.scalars t).symm.trans (Cohomology.globalEquiv X M)

def jetCut : LocalRank.jet X.T X.scalars M x (n+1) ≃ₗ[ℂ] ↥(cut (thickPoint x n) M) :=
  let _ := thick_subsingleton x n
  (jetStalk (M := M) (x := x) (n := n)).trans (singleSections (centre x n) _)

theorem jet_length : Module.finrank ℂ ↥(cut (thickPoint x n) M) =
    LocalRank.lengthAt X.T X.scalars M x (n+1) :=
  (jetCut (M := M) (x := x) (n := n)).symm.finrank_eq
end Oka.Grauert.AnalyticSpace.PrincipalParts

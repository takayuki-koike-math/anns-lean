module

public import Oka.AnalyticSpaceBasePointEquiv
public import Oka.AnalyticSpacePasteIndependent
public import Oka.ComplexStalkQuotient

/-! The residue dimension of the cokernel of a sheaf morphism is invariant under pullback of its base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def stalkIso (e : P ≅ Q) (y : Y) : G Y.scalars P y ≃ₗ[ℂ] G Y.scalars Q y :=
  LinearEquiv.ofBijective (morph Y.scalars y e.hom)
    ⟨ComplexStalk.injective _ _ _,ComplexStalk.onto _ _ _⟩

def residueIso (e : P ≅ Q) (y : Y) :
    LocalRank.space Y.T Y.scalars P y ≃ₗ[ℂ] LocalRank.space Y.T Y.scalars Q y :=
  (residueEquiv (pointIn y) star P).trans
    ((stalkIso ((pull (pointIn y)).mapIso e) star).trans (residueEquiv (pointIn y) star Q).symm)

theorem size_iso (e : P ≅ Q) (y : Y) :
    LocalRank.size Y.T Y.scalars P y = LocalRank.size Y.T Y.scalars Q y :=
  (residueIso e y).finrank_eq

theorem size_pull (k : Z ⟶ Y) (P : SheafOfModules.{0} Y.R) (z : Z) :
    LocalRank.size Z.T Z.scalars ((pull k).obj P) z =
      LocalRank.size Y.T Y.scalars P (k.base z) :=
  ((residueEquiv (pointIn z) star _).trans
    ((stalkIso (pullCompose k (pointIn z) P).symm star).trans
      (residueEquiv (pointIn z ≫ k) star P).symm)).finrank_eq

def corank (v : P ⟶ Q) (y : Y) : ℕ := LocalRank.size Y.T Y.scalars (cokernel v) y

theorem corank_iso (v : P ⟶ Q) (w : A ⟶ B) (e : P ≅ A) (d : Q ≅ B)
    (h : v ≫ d.hom = e.hom ≫ w) (y : Y) :
    corank v y = corank w y :=
  size_iso (cokernel.mapIso v w e d h) y

theorem corank_pull (k : Z ⟶ Y) (v : P ⟶ Q) (z : Z) :
    corank ((pull k).map v) z = corank v (k.base z) :=
  (size_iso (PreservesCokernel.iso (pull k) v).symm z).trans (size_pull k _ z)
end Oka.Grauert.AnalyticSpace.ResidueRank

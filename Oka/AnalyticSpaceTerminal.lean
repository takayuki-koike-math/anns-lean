module

public import Oka.AnalyticSpacePoint

/-! The reduced complex point is terminal in the full category of analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem pointData (X : AnalyticSpace) :
    MorphismData (X := X) (Y := pt) (AnalyticGerm.constArrow X star)
      (fun x => (X.scalarAt x).comp (pt.residue star)) where
  sections := by
    intro U s x
    have h : star ∈ U := x.property
    let z := pt.residue star (germ pt.R h s)
    refine ⟨⊤,fun _ _ => h,trivial,X.scalars z,fun _ => rfl⟩
  values x s := X.residue_scalar x _
  constants x w := congrArg (X.scalarAt x) (pt.residue_scalar star w)

def toPoint (X : AnalyticSpace) : X ⟶ pt := (pointData X).morphism

theorem toPoint_unique (f g : X ⟶ pt) : f = g := by
  apply ext_at (fun _ => Subsingleton.elim _ _)
  intro x
  apply RingHom.ext
  intro s
  obtain ⟨z,rfl⟩ := pt_scalar (g.base x) s
  exact (at_scalar f x (Subsingleton.elim _ (g.base x)) z).trans (g.scalar x z).symm

def pointTerminal : IsTerminal pt :=
  IsTerminal.ofUniqueHom toPoint fun _ _ => toPoint_unique _ _

theorem has_terminal : HasTerminal AnalyticSpace := pointTerminal.hasTerminal

abbrev IsProduct (j : W ⟶ X) (g : W ⟶ Z) :=
  IsPullback j g (toPoint X) (toPoint Z)

theorem product_of_limit {j : W ⟶ X} {g : W ⟶ Z} (h : IsLimit (BinaryFan.mk j g)) :
    IsProduct j g := by
  have k : IsPullback j g (pointTerminal.from X) (pointTerminal.from Z) := IsPullback.of_is_product h pointTerminal
  rwa [toPoint_unique (pointTerminal.from X) (toPoint X),toPoint_unique (pointTerminal.from Z) (toPoint Z)] at k
end Oka.Grauert.AnalyticSpace

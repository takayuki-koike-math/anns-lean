module

public import Oka.AnalyticPullbackModules
public import Oka.SquareFlatLiftEither

/-! Flat base change in every degree on the constructed analytic fibre product. No test on the square remains. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare TraceChange
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {M : SheafOfModules.{0} A.R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
variable (hf : ProperSupport f M) (hm : Coherent A.R M)

/-- Ordinary flatness of the map of local rings over one point of the new base. -/
def FlatAt (v : Grauert.Map C B r) (z : Z) : Prop :=
  let _ := (onStalk v z).toAlgebra
  Module.Flat (baseStalk B (r z)) (baseStalk C z)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z] in
theorem flatAt_iff (z : Z) : FlatAt v z ↔ BaseFlat (liftReduced v) z := Iff.rfl

include hf hm

/-- There is no flatness requirement on the original coefficient module. -/
theorem flat_change (l : ∀ z, FlatAt v z) (q : ℕ) :
    IsIso (change u v a c b q M) := by
  let _ := locally_compact u v a c b
  exact flat_pull (liftReduced u) (vertical u v a c b) (liftReduced v) (square u v a c b)
    a.scalars (constants u v a c) b.scalars c.scalars a b (atlas u v a c b) c hf hm
    (cartesian u v a c b) (fun z => (jets u v a c b z).jets) (coherent u v a c b) l q

/-- The two flatness criteria can also be used on different parts of a single base. -/
theorem mixed_change (q : ℕ) (l : ∀ z, FlatAt v z ∨
    (FlatAlong (liftReduced u) M (r z) a.scalars ∧
      Good (liftReduced u) q (r z) a.scalars M)) :
    IsIso (change u v a c b q M) := by
  let _ := locally_compact u v a c b
  exact either_pull (liftReduced u) (vertical u v a c b) (liftReduced v) (square u v a c b)
    a.scalars (constants u v a c) b.scalars c.scalars a b (atlas u v a c b) c hf hm
    (cartesian u v a c b) (fun z => (jets u v a c b z).jets) (coherent u v a c b)
    b.coherent c.coherent q l
end Oka.Grauert.AnalyticPullback

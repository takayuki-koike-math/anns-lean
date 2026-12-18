module

public import Oka.FibreStalkLinear
public import Oka.SteinFactorDerived

/-! Higher direct images split over the Stein components linearly over the base stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
open ComplexStalk
variable (M : SheafOfModules.{0} A.R) (q : ℕ)
open StalkModule

/-- Higher direct images along all the components, with scalar action by
the local homomorphisms along the actual finite factor. -/
def linearStalks (p : Y) :
    let _ := structureAt b.scalars (imageModule g q M) p
    let _ := FibreStalk.productModule (finiteMap a b g hf).ringMap
      (atlas a b g hf).scalars (imageModule (connectedMap a b g hf) q M) p
    G b.scalars (imageModule g q M) p ≃ₗ[StalkRing.stalk B.R p]
      (∀ z : Fiber (δ f) p,
        G (atlas a b g hf).scalars (imageModule (connectedMap a b g hf) q M) z.val) :=
  let _ := hausdorff a b g hf
  (FibreStalk.linearVia b.scalars p (derived a b g hf M q).symm).trans
    (FibreStalk.linear (finiteMap a b g hf).ringMap b.scalars (atlas a b g hf).scalars _
      ((finiteMap a b g hf).scalars _ _) (finite_out a b g hf) p)

theorem linearStalks_apply (p : Y) (z : G b.scalars (imageModule g q M) p) :
    linearStalks a b g hf M q p z = stalks a b g hf M q p z := rfl
end Oka.Grauert.SteinFactor

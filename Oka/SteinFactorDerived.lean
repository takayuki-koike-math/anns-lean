module

public import Oka.SteinFactorUniqueness
public import Oka.FibreStalkSupport
public import Oka.OpenSupportEquality

/-! Splitting higher direct-image stalks into the contributions over the components of each fibre. -/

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


/-- Direct image by the finite factor is exact. -/
def derived :
    push (finiteMap a b g hf).ringMap (imageModule (connectedMap a b g hf) q M) ≅
      imageModule g q M :=
  let _ := hausdorff a b g hf
  finite_composition (connectedMap a b g hf) (finiteMap a b g hf) (finite_out a b g hf) M q ≪≫
    eqToIso (congrArg (fun t : Map A B f => imageModule t q M) (composite a b g hf))

def stalks (p : Y) :
    G b.scalars (imageModule g q M) p ≃ₗ[ℂ]
      (∀ z : Fiber (δ f) p,
        G (atlas a b g hf).scalars (imageModule (connectedMap a b g hf) q M) z.val) :=
  let _ := hausdorff a b g hf
  (FibreStalk.via b.scalars p (derived a b g hf M q).symm).trans
    (FibreStalk.equivalence (finiteMap a b g hf).ringMap b.scalars (atlas a b g hf).scalars _
      ((finiteMap a b g hf).scalars _ _) (finite_out a b g hf) p)

theorem support :
    moduleSupport (imageModule g q M) =
      δ f '' moduleSupport (imageModule (connectedMap a b g hf) q M) := by
  have := hausdorff a b g hf
  rw [← Locality.support_iso (derived a b g hf M q)]
  exact FibreStalk.support _ b.scalars _ (finite_out a b g hf)

theorem coherent (hM : Coherent A.R M) :
    Coherent (functions a b g hf).R (imageModule (connectedMap a b g hf) q M) := by
  have := hausdorff a b g hf
  have := locally_compact a b g hf
  have := second_countable a b g hf
  exact proper_coherent (connectedMap a b g hf) a (atlas a b g hf) (proper_point a b g hf) hM q
end Oka.Grauert.SteinFactor

module

public import Oka.AnalyticPullbackFlatChange
public import Oka.SquareSupportApplications

/-! Base change along any holomorphic map for a flat family with surjective specialization, including the locally constant dimension criterion. -/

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

include hf hm

theorem base_change (q : ℕ) (l : ∀ z : Z, FlatAlong (liftReduced u) M (r z) a.scalars)
    (s : ∀ z : Z, Good (liftReduced u) q (r z) a.scalars M) :
    IsIso (change u v a c b q M) :=
  mixed_change u v a c b hf hm q (fun z => Or.inr ⟨l z,s z⟩)

theorem constant (q : ℕ) (l : ∀ x, FlatOver (liftReduced u) M a.scalars x)
    (s : ∀ z : Z, ∀ᶠ y in 𝓝 (r z),
      ClosedFibre.h (liftReduced u) M b.scalars a.scalars q y =
        ClosedFibre.h (liftReduced u) M b.scalars a.scalars q (r z)) :
    IsIso (change u v a c b q M) :=
  base_change u v a c b hf hm q (fun _ x _ => l x)
    (fun z => ((ClosedFibre.adjacent (liftReduced u) b.scalars a.scalars a b hf hm rfl l
      b.coherent (fun _ => Function.injective_id) q (r z)).mp (s z)).1)

def flatIso (l : ∀ z, FlatAt v z) (q : ℕ) :
    (Ringed.back v.ringMap).obj (ProperBase.im u.ringMap M q) ≅
      ProperBase.im (vertical u v a c b).σ (moduleOn u v a c b M) q :=
  let _ := flat_change u v a c b hf hm l q
  asIso (change u v a c b q M)

theorem flatIso_hom (l : ∀ z, FlatAt v z) (q : ℕ) :
    (flatIso u v a c b hf hm l q).hom = change u v a c b q M := rfl
end Oka.Grauert.AnalyticPullback

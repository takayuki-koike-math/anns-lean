module

public import Oka.AnalyticSpaceLocal

/-! Reduced analytic spaces, maps from them, and the canonical morphism from the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
variable [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]

def ofReduced (a : Atlas A) : AnalyticSpace where
  carrier := U
  A := A
  atlas := a
  R := A.R
  T := unthick A
  scalars := a.scalars
  presented := AnalyticChart.presented a
  coherent := a.coherent

def ofMap (a : Atlas A) (b : Atlas B)
    {f : TopCat.of U ⟶ TopCat.of V} (l : Grauert.Map A B f) :
    ofReduced a ⟶ ofReduced b :=
  ⟨f,l,liftReduced l,AnalyticChart.reduced a b l⟩

theorem reduce_constant (X : AnalyticSpace) (z : ℂ) :
    X.T.map ⊤ (X.scalars z) = X.atlas.scalars z := by
  apply X.A.ext
  intro x
  exact (eval_germ X.T x.property _).symm.trans
    ((X.residue_scalar x.val z).trans (X.atlas.ev_scalars z x).symm)

def fromReduced (a : Atlas A) {f : TopCat.of U ⟶ TopCat.of Y} (l : Grauert.Map A Y.A f) :
    ofReduced a ⟶ Y where
  base := f
  hol := l
  lift := AnalyticGerm.fromReduced Y.T l
  linear := by
    apply (preserves_iff _).mpr
    intro z
    change pull l.ringMap ⊤ (Y.T.map ⊤ (Y.scalars z)) = a.scalars z
    rw [reduce_constant]
    exact (preserves_iff _).mp (AnalyticChart.reduced a Y.atlas l) z

theorem reduced_ext {a : Atlas A} {f g : ofReduced a ⟶ Y}
    (h : ∀ x : U, f.base x = g.base x) : f = g := by
  have e : f.base = g.base := by ext x : 1; exact h x
  obtain ⟨j,l,s,q⟩ := f
  obtain ⟨k,r,t,p⟩ := g
  change j = k at e
  subst k
  have d := AnalyticGerm.map_ext l r
  subst r
  have w : s = t := (AnalyticGerm.lift_unique Y.T s).trans (AnalyticGerm.lift_unique Y.T t).symm
  subst t
  rfl

abbrev reduction (X : AnalyticSpace) := ofReduced X.atlas

def redMap (X : AnalyticSpace) : X.reduction ⟶ X :=
  fromReduced X.atlas (Grauert.Map.id X.A)

def reduceMap (f : X ⟶ Y) : X.reduction ⟶ Y.reduction :=
  ofMap X.atlas Y.atlas f.hol

theorem red_naturality (f : X ⟶ Y) : reduceMap f ≫ redMap Y = redMap X ≫ f :=
  reduced_ext fun _ => rfl

def reduceFunctor : AnalyticSpace ⥤ AnalyticSpace where
  obj X := X.reduction
  map f := reduceMap f
  map_id _ := reduced_ext fun _ => rfl
  map_comp _ _ := reduced_ext fun _ => rfl

def reductionToSelf : reduceFunctor ⟶ 𝟭 AnalyticSpace where
  app X := redMap X
  naturality _ _ f := red_naturality f
end Oka.Grauert.AnalyticSpace

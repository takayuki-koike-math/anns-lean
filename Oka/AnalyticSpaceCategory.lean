module

public import Oka.AnalyticSpace

/-! Category of complex analytic spaces. Equalities compare the full maps of stalks, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

/-- The same open section at a common image point gives the same output germ.
Using two membership proofs avoids any transport of local rings. -/
def Agree (f g : Hom X Y) : Prop :=
  ∀ (x : X) (U : Opens Y) (p : f.base x ∈ U) (q : g.base x ∈ U) (s : Coeff Y.R U),
    f.stalkMap x (germ Y.R p s) = g.stalkMap x (germ Y.R q s)

theorem Hom.ext {f g : Hom X Y} (p : ∀ x : X, f.base x = g.base x) (k : Agree f g) : f = g := by
  have t : f.base = g.base := by
    ext x : 1
    exact p x
  obtain ⟨a,l,m,e⟩ := f
  obtain ⟨b,r,n,h⟩ := g
  change a = b at t
  subst b
  have u := AnalyticGerm.map_ext l r
  subst r
  have v : m = n := by
    apply lift_ext
    intro x
    apply RingHom.ext
    intro s
    obtain ⟨U,_,w,s,rfl⟩ := StalkRing.repr s (show a x ∈ (⊤ : Opens Y) from trivial)
    exact k x U w w s
  subst n
  rfl

theorem Hom.agree {f g : Hom X Y} (h : f = g) : Agree f g := by
  subst g
  exact fun _ _ _ _ _ => rfl

theorem identity_at (x : X) (s : stalk X.R x) : (identity X).stalkMap x s = s := by
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  exact pullAt_germ (identity X).lift x (show (identity X).base x ∈ U from h) a

theorem compose_at (f : Hom X Y) (g : Hom Y Z) (x : X) (s : stalk Z.R (g.base (f.base x))) :
    (compose f g).stalkMap x s = f.stalkMap x (g.stalkMap (f.base x) s) :=
  f.lift.comp_stalk g.lift x s

instance : Category AnalyticSpace where
  Hom := Hom
  id := identity
  comp := compose
  id_comp _ := Hom.ext (fun _ => rfl) fun x _ _ _ _ =>
    (compose_at _ _ x _).trans (identity_at x _)
  comp_id f := Hom.ext (fun _ => rfl) fun x _ _ _ _ =>
    (compose_at _ _ x _).trans (congrArg (f.stalkMap x) (identity_at _ _))
  assoc f g h := Hom.ext (fun _ => rfl) fun x _ _ _ _ =>
    (compose_at (compose f g) h x _).trans ((compose_at f g x _).trans
      ((congrArg (f.stalkMap x) (compose_at g h (f.base x) _).symm).trans
        (compose_at f (compose g h) x _).symm))

/-- Underlying topological space. The functor forgets nilpotent information. -/
def points : AnalyticSpace ⥤ TopCat.{0} where
  obj X := TopCat.of X
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

theorem base_apply {f g : X ⟶ Y} (h : f = g) (x : X) : f.base x = g.base x :=
  congrArg (fun t : Hom X Y => t.base x) h

theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).base x = g.base (f.base x) := rfl

theorem comp_stalk (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (s : stalk Z.R (g.base (f.base x))) :
    (f ≫ g).stalkMap x s = f.stalkMap x (g.stalkMap (f.base x) s) :=
  compose_at f g x s

theorem comp_section (f : X ⟶ Y) (g : Y ⟶ Z) (U : Opens Z) (s : Coeff Z.R U) :
    pull (f ≫ g).lift.σ U s = pull f.lift.σ (pre g.base U) (pull g.lift.σ U s) := rfl
end Oka.Grauert.AnalyticSpace

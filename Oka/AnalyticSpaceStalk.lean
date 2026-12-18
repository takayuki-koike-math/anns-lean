module

public import Oka.AnalyticSpaceLocal

/-! Changing the written image point of a stalk homomorphism along an equality, with composition and extensionality. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

/-- The induced map on local rings with an explicitly specified image point. -/
def Hom.atPoint (f : Hom X Y) (x : X) {y : Y} (h : f.base x = y) : Y.LocalRing y →+* X.LocalRing x :=
  h ▸ f.stalkMap x

theorem at_rfl (f : X ⟶ Y) (x : X) : f.atPoint x rfl = f.stalkMap x := rfl

theorem at_germ (f : X ⟶ Y) (x : X) {y : Y} (e : f.base x = y)
    {U : Opens Y} (h : y ∈ U) (s : Coeff Y.R U) :
    f.atPoint x e (germ Y.R h s) = f.stalkMap x (germ Y.R (e.symm ▸ h) s) := by
  subst y
  rfl

theorem at_scalar (f : X ⟶ Y) (x : X) {y : Y} (e : f.base x = y) (s : ℂ) :
    f.atPoint x e (Y.scalarAt y s) = X.scalarAt x s := by
  subst y
  exact f.scalar x s

theorem at_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) {y : Y} {z : Z}
    (e : f.base x = y) (k : g.base y = z) (t : (f ≫ g).base x = z) (s : Z.LocalRing z) :
    (f ≫ g).atPoint x t s = f.atPoint x e (g.atPoint y k s) := by
  subst z
  subst y
  exact comp_stalk f g x s

theorem at_equal {f g : X ⟶ Y} (h : f = g) (x : X) {y : Y}
    (e : f.base x = y) (k : g.base x = y) : f.atPoint x e = g.atPoint x k := by
  subst g
  rfl

theorem ext_at {f g : X ⟶ Y} (p : ∀ x : X, f.base x = g.base x)
    (k : ∀ x, f.atPoint x (p x) = g.stalkMap x) : f = g := by
  apply Hom.ext p
  intro x U hx hy s
  exact (at_germ f x (p x) hy s).symm.trans (DFunLike.congr_fun (k x) _)

theorem ext_common {f g : X ⟶ Y} (i : X → Y)
    (e : ∀ x, f.base x = i x) (t : ∀ x, g.base x = i x)
    (h : ∀ x, f.atPoint x (e x) = g.atPoint x (t x)) : f = g := by
  apply Hom.ext (fun x => (e x).trans (t x).symm)
  intro x U hx hy s
  have l : i x ∈ U := (e x) ▸ hx
  exact (at_germ f x (e x) l s).symm.trans
    ((DFunLike.congr_fun (h x) _).trans (at_germ g x (t x) l s))

theorem at_surjective {f : X ⟶ Y} {x : X} {y : Y}
    (h : Function.Surjective (f.stalkMap x)) (e : f.base x = y) :
    Function.Surjective (f.atPoint x e) := by
  subst y
  exact h
end Oka.Grauert.AnalyticSpace

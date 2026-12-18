module

public import Oka.AnalyticSpaceMaps
public import Oka.AnalyticSpaceImmersion

/-! Morphisms into a subspace can be constructed by lifting points and checking the stalk kernels. No chosen presentation of the subspace is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (i : Z ⟶ Y) (j : TopCat.of X ⟶ TopCat.of Z)
variable (e : ∀ x : X, f.base x = i.base (j x))
variable (φ : ∀ x : X, Z.LocalRing (j x) →+* X.LocalRing x)

theorem at_residue (f : X ⟶ Y) (x : X) {y : Y} (k : f.base x = y) (s : Y.LocalRing y) :
    X.residue x (f.atPoint x k s) = Y.residue y s := by
  subst y
  exact f.residue x s

def Extends : Prop := ∀ x s, φ x (i.stalkMap (j x) s) = f.atPoint x (e x) s

variable (o : ∀ z, Function.Surjective (i.stalkMap z))
variable (h : Extends f i j e φ)

include h o in
theorem descent_data : MorphismData j φ where
  values x s := by
    obtain ⟨r,rfl⟩ := o (j x) s
    exact (congrArg (X.residue x) (h x r)).trans
      ((at_residue f x (e x) r).trans (i.residue (j x) r).symm)
  constants x z := by
    exact (congrArg (φ x) (i.scalar (j x) z).symm).trans
      ((h x _).trans (at_scalar f x (e x) z))
  sections := by
    intro U s x
    have hx : j x.val ∈ U := x.property
    obtain ⟨r,hr⟩ := o (j x.val) (germ Z.R hx s)
    obtain ⟨V,_,p,t,rfl⟩ := StalkRing.repr r (show i.base (j x.val) ∈ (⊤ : Opens Y) from trivial)
    have a := (pullAt_germ i.lift (j x.val) p t).symm.trans hr
    obtain ⟨Q,hq,k,l,m⟩ := StalkRing.common a
    have u : pre j Q ≤ pre f.base V := by
      intro y hy
      change f.base y ∈ V
      rw [e]
      exact k hy
    refine ⟨pre j Q,pre_le j l,hq,ρ X.R u (pull f.lift.σ V t),fun y => ?_⟩
    have p' : i.base (j y.val) ∈ V := k y.property
    have s' : i.stalkMap (j y.val) (germ Y.R p' t) =
        germ Z.R (l (show j y.val ∈ Q from y.property)) s := by
      have a' := congrArg (germ Z.R (show j y.val ∈ Q from y.property)) m
      rw [StalkRing.restrict,StalkRing.restrict] at a'
      exact (pullAt_germ i.lift _ p' t).trans a'
    refine (StalkRing.restrict X.R u y.property _).trans ?_
    exact (pullAt_germ f.lift y.val (u y.property) t).symm.trans
      ((at_germ f y.val (e y.val) p' t).symm.trans
        ((h y.val _).symm.trans (congrArg (φ y.val) s')))

include h o in
theorem descent_exists : ∃ g : X ⟶ Z, g ≫ i = f := by
  let k := descent_data f i j e φ o h
  refine ⟨k.morphism,Eq.symm ?_⟩
  apply ext_at e
  intro x
  apply RingHom.ext
  intro s
  exact (h x s).symm.trans ((DFunLike.congr_fun (k.stalkMap x).symm _).trans
    (comp_stalk k.morphism i x s).symm)

include o in
theorem descent_of_kernel (t : ∀ x, RingHom.ker (i.stalkMap (j x)) ≤
    RingHom.ker (f.atPoint x (e x))) : ∃ g : X ⟶ Z, g ≫ i = f := by
  let w (x : X) := (i.stalkMap (j x)).liftOfSurjective (o (j x)) ⟨f.atPoint x (e x),t x⟩
  apply descent_exists f i j e w o
  exact fun x s => DFunLike.congr_fun
    (RingHom.liftOfSurjective_comp _ (o (j x)) ⟨f.atPoint x (e x),t x⟩) s
end Oka.Grauert.AnalyticSpace

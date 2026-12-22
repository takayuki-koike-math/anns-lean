module

public import Oka.HyperMapOneFibre
public import Oka.BundleMapChangeImage

/-! A natural comparison on a pair of arbitrary Cartesian diagrams with composable maps to the base. Only stability over the intermediate base is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) {φ : K ⟶ L}
variable (h : AdaptedDegree f φ k n) (o : IsPullback a b f (i ≫ k))

def viaSquare (w : IsPullback d b g i) (e : d ≫ j = a) (n : ℤ) :
    pushFunctor j g n ⋙ pull i ⟶ pushFunctor a b n :=
  pushComparison j w n ≫ eqToHom (congrArg (fun x => pushFunctor x b n) e)

theorem viaSquare_at (w : IsPullback d b g i) (e : d ≫ j = a)
    (v : StableDegree g (changed j K) n) :
    InvertibleAt K (viaSquare w e n) := by
  subst a
  simp only [viaSquare,eqToHom_refl,comp_id]
  let _ := v.comparison w
  exact pushComparison_iso (K := K) j w n

theorem inside_square :
    IsPullback (s.lift a (b ≫ i) (o.w.trans (assoc _ _ _).symm)) b g i := by
  apply IsPullback.of_right _ (s.lift_snd _ _ _) s
  rw [s.lift_fst]
  exact o

def pushTransition (n : ℤ) : pushFunctor j g n ⋙ pull i ⟶ pushFunctor a b n :=
  viaSquare (inside_square s o) (s.lift_fst _ _ _) n

theorem pushTransition_at (v : StableDegree g (changed j K) n) :
    InvertibleAt K (pushTransition s o n) :=
  viaSquare_at (inside_square s o) (s.lift_fst _ _ _) v

def transitionIso (v : StableDegree g (changed j K) n) :
    (pull i).obj (pushGroup j g K n) ≅ pushGroup a b K n :=
  (pushTransition_at s o v).isoApp

def transitionSquare (v : StableDegree g (changed j K) n) (w : StableDegree g (changed j L) n)
    (φ : K ⟶ L) :
    Change i ((pushFunctor j g n).map φ) ((pushFunctor a b n).map φ) :=
  ⟨transitionIso s o v,transitionIso s o w,(pushTransition_at s o v).natural
    (pushTransition_at s o w) φ⟩
end Oka.Grauert.AnalyticSpace.Cohomology

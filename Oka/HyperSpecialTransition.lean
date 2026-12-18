module

public import Oka.HyperSpecialDegree
public import Oka.HyperPushTransition

/-! The comparison map itself is a pullback of arrows for any subsequent base change in a stable degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 130000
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
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))

theorem hyperChange_via (w : IsPullback d b g i) (e : d ≫ j = a)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    (pull i).map (hyperChange s K n) ≫ (viaSquare w e n).app K =
      (pullCompose k i (originalGroup f K n)).inv ≫ hyperChange o K n := by
  subst a
  simp only [viaSquare,eqToHom_refl,comp_id]
  rw [hyperChange_factor s w K n,Iso.inv_hom_id_assoc]

def ChangeTransition (n : ℤ) (e : pushFunctor j g n ⋙ pull i ⟶ pushFunctor a b n) : Prop :=
  ∀ K, (pull i).map (hyperChange s K n) ≫ e.app K =
    (pullCompose k i (originalGroup f K n)).inv ≫ hyperChange o K n

theorem changeTransition_via (w : IsPullback d b g i) (e : d ≫ j = a) (n : ℤ) :
    ChangeTransition s o n (viaSquare w e n) :=
  fun K => hyperChange_via s o w e K n

theorem changeTransition (n : ℤ) :
    ChangeTransition s o n (pushTransition s o n) :=
  changeTransition_via s o (inside_square s o) (s.lift_fst _ _ _) n

@[reassoc]
theorem hyperChange_transition (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    (pull i).map (hyperChange s K n) ≫ (pushTransition s o n).app K =
      (pullCompose k i (originalGroup f K n)).inv ≫ hyperChange o K n :=
  changeTransition s o n K

def specialTransition (v : StableDegree g (changed j K) n) :
    Change i (hyperChange s K n) (hyperChange o K n) :=
  ⟨(pullCompose k i (originalGroup f K n)).symm,transitionIso s o v,
    hyperChange_transition s o K n⟩

def stableCokernels (v : StableDegree g (changed j K) n) :
    (pull i).obj (cokernel (hyperChange s K n)) ≅ cokernel (hyperChange o K n) :=
  (specialTransition s o v).cokernels
end Oka.Grauert.AnalyticSpace.Cohomology

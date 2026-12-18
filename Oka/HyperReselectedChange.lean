module

public import Oka.HyperPullIdentity

/-! The canonical comparison is independent of the presentation of the analytic fibre product, already as a transformation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 143000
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
variable (s : IsPullback j g f k) {c : T ⟶ Z} (u : IsPullback a c f k)

theorem hyperChange_over_eq {l : Z ⟶ Y} (e : l = k) (h : IsPullback a c f l)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    eqToHom (congrArg (fun i => (pull i).obj (originalGroup f K n)) e) ≫
      hyperChange u K n = hyperChange h K n := by
  subst l
  rw [eqToHom_refl,id_comp]

theorem hyperChange_transport (w : IsPullback d c g (𝟙 Z)) (e : d ≫ j = a)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    hyperChange s K n ≫ (transportPush w e n).app K = hyperChange u K n := by
  subst a
  simp only [transportPush,eqToHom_refl,comp_id,pushIdentity,NatTrans.comp_app,Functor.whiskerLeft_app]
  apply (cancel_epi (eqToHom (congrArg (fun i => (pull i).obj (originalGroup f K n))
    (id_comp k)))).mp
  rw [hyperChange_over_eq u (id_comp k) (w.paste_horiz s),hyperChange_factor s w]
  exact pull_identity_factor_assoc k (hyperChange s K n) ((pushComparison j w n).app K)

def ChangeReselection (n : ℤ) (e : pushFunctor j g n ⟶ pushFunctor a c n) : Prop :=
  ∀ K, hyperChange s K n ≫ e.app K = hyperChange u K n

theorem changeReselection_over (w : IsPullback d c g (𝟙 Z)) (e : d ≫ j = a) (n : ℤ) :
    ChangeReselection s u n (reselectOver s w e n).val := by
  exact fun K => hyperChange_transport s u w e K n

theorem changeReselection (n : ℤ) : ChangeReselection s u n (pushReselect s u n) :=
  changeReselection_over s u (reselect_square s u) (s.lift_fst _ _ _) n

@[reassoc]
theorem hyperChange_reselect (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    hyperChange s K n ≫ (pushReselect s u n).app K = hyperChange u K n :=
  changeReselection s u n K

theorem hyperChangeFunctor_reselect (n : ℤ) :
    hyperChangeFunctor s n ≫ pushReselect s u n = hyperChangeFunctor u n := by
  apply NatTrans.ext
  funext K
  exact hyperChange_reselect s u K n
end Oka.Grauert.AnalyticSpace.Cohomology

module

public import Oka.HyperFactoredChange
public import Oka.HyperPushChoice

/-! Compatibility of the canonical pullback comparison with the identity of an analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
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
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

theorem unit_pull_identity (M : SheafOfModules.{0} Z.R) :
    Ringed.unit (AnalyticSpace.identity Z).lift.σ M ≫
      (Transfer.direct (AnalyticSpace.identity Z).lift.σ).map ((pullIdentity Z).hom.app M) = 𝟙 M :=
  CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app
    (Ringed.adjunction (identity Z).lift.σ) CategoryTheory.Adjunction.id M

theorem unit_over_eq {h : Z ⟶ Y} (e : h = k) (M : SheafOfModules.{0} Y.R) :
    HEq (Ringed.unit h.lift.σ M ≫ (Transfer.direct h.lift.σ).map
      (eqToHom (congrArg (fun l => (pull l).obj M) e))) (Ringed.unit k.lift.σ M) := by
  subst h
  simp only [eqToHom_refl,CategoryTheory.Functor.map_id,comp_id,heq_eq_eq]

theorem pullCompose_identity (k : Z ⟶ Y) (M : SheafOfModules.{0} Y.R) :
    (pullCompose k (𝟙 Z) M).hom ≫ (pullIdentity Z).hom.app ((pull k).obj M) =
      eqToHom (congrArg (fun l => (pull l).obj M) (id_comp k)) := by
  apply Ringed.unique (𝟙 Z ≫ k).lift.σ
  rw [Functor.map_comp,← assoc,pullCompose_unit]
  change (Ringed.unit k.lift.σ M ≫ (Transfer.direct k.lift.σ).map
      (Ringed.unit (AnalyticSpace.identity Z).lift.σ ((pull k).obj M))) ≫ (Transfer.direct k.lift.σ).map
      ((Transfer.direct (AnalyticSpace.identity Z).lift.σ).map ((pullIdentity Z).hom.app ((pull k).obj M))) = _
  rw [assoc,← Functor.map_comp,unit_pull_identity]
  change Ringed.unit k.lift.σ M ≫ (Transfer.direct k.lift.σ).map (𝟙 ((pull k).obj M)) = _
  rw [CategoryTheory.Functor.map_id,comp_id]
  exact eq_of_heq (unit_over_eq (id_comp k) M).symm

@[reassoc]
theorem pull_identity_factor {P : SheafOfModules.{0} Y.R} {Q : SheafOfModules.{0} Z.R}
    (k : Z ⟶ Y) (v : (pull k).obj P ⟶ Q) :
    eqToHom (congrArg (fun l => (pull l).obj P) (id_comp k)) ≫ v ≫ (pullIdentity Z).inv.app Q =
      (pullCompose k (𝟙 Z) P).hom ≫ (pull (𝟙 Z)).map v := by
  have h : v ≫ (pullIdentity Z).inv.app Q =
      (pullIdentity Z).inv.app ((pull k).obj P) ≫ (pull (𝟙 Z)).map v :=
    (pullIdentity Z).inv.naturality v
  rw [h,← pullCompose_identity,assoc,Iso.hom_inv_id_app_assoc]
end Oka.Grauert.AnalyticSpace.Cohomology

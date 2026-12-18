module

public import Oka.HyperPushReselect

/-! Functoriality in the coefficients of comparisons of the pushforward along any two choices of the pullback diagram. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 79000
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
variable (s : IsPullback j g f k) {c : T ⟶ Z} (u : IsPullback a c f k)

theorem reselect_square : IsPullback (s.lift a c u.w) c g (𝟙 Z) := by
  apply IsPullback.of_right _ ((s.lift_snd _ _ _).trans (Category.comp_id _).symm) s
  rw [s.lift_fst,Category.id_comp]
  exact u

def Reselects {f : X ⟶ Y} (n : ℤ) (e : pushFunctor j g n ⟶ pushFunctor a c n) : Prop :=
  ∀ (K : CochainComplex.Plus (SheafOfModules.{0} X.R)),
    (∀ r, ProperSupport f.base (K.obj.X r)) →
    (∀ r, Coherent X.R (K.obj.X r)) → IsIso (e.app K)

def reselectOver (s : IsPullback j g f k) {d : T ⟶ W} (w : IsPullback d c g (𝟙 Z)) (v : d ≫ j = a)
    (n : ℤ) : {e : pushFunctor j g n ⟶ pushFunctor a c n // Reselects (f := f) n e} :=
  ⟨transportPush w v n,fun _ p l => flat_transportPush w v p l n s⟩

def pushReselect (n : ℤ) : pushFunctor j g n ⟶ pushFunctor a c n :=
  (reselectOver s (reselect_square s u) (s.lift_fst _ _ _) n).val

theorem reselects (n : ℤ) : Reselects (f := f) n (pushReselect s u n) :=
  (reselectOver s (reselect_square s u) (s.lift_fst _ _ _) n).property

theorem reselect_iso (p : ∀ r, ProperSupport f.base (K.obj.X r))
    (l : ∀ r, Coherent X.R (K.obj.X r)) (n : ℤ) :
    IsIso ((pushReselect s u n).app K) :=
  reselects s u n K p l
end Oka.Grauert.AnalyticSpace.Cohomology

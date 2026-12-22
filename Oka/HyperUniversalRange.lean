module

public import Oka.HyperFibreRange
public import Oka.HyperFibreComparison

/-! A single finite set works for the total cohomology of all the base changes along an adapted piece and for their fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (u : Row.Adapted f K.obj k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
variable (l : ℤ)
variable [PreconnectedSpace Z] (z : Z)
open Hyper.Pages
variable [K.obj.IsStrictlyGE l]

include u s

theorem push_outside (n : ℤ) (h : n+l ∉ profileDegrees (profile f K.obj (k.base z))) :
    IsZero (pushGroup j g K (n+l)) :=
  (after_profile u s l z).zero (afterLimit j g K l n) (fun _ v => h (visible_degree l v))

include o in
theorem universal_outside (n : ℤ) (h : n+l ∉ profileDegrees (profile f K.obj (k.base z))) :
    IsZero (pushGroup a b K (n+l)) :=
  push_vanish u s o l z n (fun _ v => h (visible_degree l v))

include l z in
theorem universal_range :
    ∃ S : Set ℤ, S.Finite ∧
      (∀ m ∉ S, IsZero (pushGroup j g K m)) ∧
      (∀ (w : Z) m, m ∉ S → IsZero (fibreGroup f K (k.base w) m)) ∧
      ∀ {T D : AnalyticSpace} {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z},
        IsPullback a b f (i ≫ k) → ∀ m ∉ S, IsZero (pushGroup a b K m) := by
  refine ⟨_,degree_finite (k.base z) u.terms,?_,?_,?_⟩
  · intro m h
    simpa only [sub_add_cancel] using push_outside u s l z (m-l) (by simpa only [sub_add_cancel])
  · intro w m h
    have e : m-l+l ∉ profileDegrees (profile f K.obj (k.base w)) := by
      rw [sub_add_cancel,u.profile_constant s w z]
      exact h
    simpa only [sub_add_cancel] using outside_degree l (k.base w) u.terms (m-l) e
  · intro T D a b i o m h
    simpa only [sub_add_cancel] using universal_outside u s o l z (m-l) (by simpa only [sub_add_cancel])
end Oka.Grauert.AnalyticSpace.Cohomology

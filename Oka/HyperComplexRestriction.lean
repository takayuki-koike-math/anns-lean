module

public import Oka.HyperComplexTransport

/-! A good locus on a new base, independent of the chosen pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000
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

def ComplexOn (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (k : Z ⟶ Y) (z : Z) :=
  z ∉ complexException (pullback.snd f k) (changed (pullback.fst f k) K)

include t

theorem complex_along (s : IsPullback j g f k) (w : IsPullback d b g i)
    (h : ∀ z, i.base z ∉ complexException g (changed j K))
    (u : d ≫ j = a) (p : D) : p ∉ complexException b (changed a K) := by
  subst a
  exact complex_good_iso (changed_terms (changed_terms t s) w)
    (changedCompose j d K).symm (changed_terms t (w.paste_horiz s))
    (complex_stable (changed_terms t s) w h p)

theorem complex_reselect (s : IsPullback j g f k)
    (h : ∀ z, z ∉ complexException g (changed j K))
    {b : T ⟶ Z} (w : IsPullback a b f k) (z : Z) :
    z ∉ complexException b (changed a K) := by
  let d := s.lift a b w.w
  have v : d ≫ j = a := s.lift_fst _ _ _
  have e : d ≫ g = b ≫ 𝟙 Z := (s.lift_snd _ _ _).trans (Category.comp_id _).symm
  have l : IsPullback d b g (𝟙 Z) :=
    IsPullback.of_right (by rw [v,Category.id_comp]; exact w) e s
  exact complex_along t s l (fun z => h z) v z

theorem ComplexOn.square (h : ∀ z, ComplexOn f K k z)
    (s : IsPullback j g f k) (z : Z) : z ∉ complexException g (changed j K) :=
  complex_reselect t (FibreProduct.canonical f k) h s z

theorem ComplexOn.restrict (i : D ⟶ Z) (h : ∀ p, ComplexOn f K k (i.base p))
    (p : D) : ComplexOn f K (i ≫ k) p := by
  let s := FibreProduct.canonical f k
  let w := FibreProduct.canonical (pullback.snd f k) i
  exact complex_reselect t (w.paste_horiz s) (complex_along t s w h rfl)
    (FibreProduct.canonical f (i ≫ k)) p
end Oka.Grauert.AnalyticSpace.Cohomology

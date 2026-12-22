module

public import Oka.HyperTermSupport
public import Oka.HyperEnds

/-! Grauert on any bounded-below cochain complex of coherent modules with proper termwise supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (L : CochainComplex.Plus (SheafOfModules.{0} R))

include a b m

theorem cochain_on_support (p : ∀ i, ProperSupport f (L.obj.X i))
    (s : ∀ i, SeparatedOnSupport f (L.obj.X i)) (t : ∀ i, Coherent R (L.obj.X i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj (DerivedCategory.Plus.Q.obj L)) :=
  a.hyper_on_support b m _ (term_proper L p) (term_separated L s) (a.stable_coherent.terms L t) n

theorem cochain_support [T2Space X] (p : ∀ i, ProperSupport f (L.obj.X i))
    (t : ∀ i, Coherent R (L.obj.X i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj (DerivedCategory.Plus.Q.obj L)) :=
  a.hyper_support b m _ (term_proper L p) (a.stable_coherent.terms L t) n

theorem cochain_grauert [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (L.obj.X i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj (DerivedCategory.Plus.Q.obj L)) :=
  a.hyper_grauert b m _ p (a.stable_coherent.terms L t) n
end Oka.Grauert.Ringed.IsComplexSpace

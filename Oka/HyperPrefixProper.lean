module

public import Oka.HyperFibreFinite
public import Oka.HyperPrefixCriterion

/-! A finite prefix always has locally finite term supports. Its projection computes each earlier direct image even after arbitrary termwise pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 116000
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

theorem prefix_terms (p : ∀ r, ProperSupport f.base (K.obj.X r))
    (l : ∀ r, Coherent X.R (K.obj.X r)) (m : ℤ) :
    ProperTerms f (prefixTo K m).obj := by
  obtain ⟨b,u⟩ := K.property
  refine ProperTerms.interval
    (fun i => Godement.proper_subset (p i) (window_smaller K _ _ i))
    (window_coherent l _ _) b m ?_
  intro i v
  by_cases h : Hyper.Terms.active ((-m : ℤ) : EInt) ⊤ i
  · have e : -m ≤ -i := by simpa using h.1
    exact (K.obj.isZero_of_isStrictlyGE b i (by
      rw [mem_Icc] at v
      omega)).of_iso (termIso K.obj h)
  exact off_zero K.obj h

def prefixProject (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (m : ℤ) :
    K ⟶ prefixTo K m :=
  (wholeWindow K).inv ≫ (upperCut K m).g

attribute [local instance] Hyper.direct_left Hyper.direct_comparison Exchange.complex_additive

theorem prefix_image (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (m n : ℤ) (h : n < m) :
    IsIso ((directCoh f.lift.σ n).map (prefixProject K m)) := by
  erw [prefixProject,Functor.map_comp]
  exact (prefixIso f K m n h).isIso_hom

theorem push_prefix (j : W ⟶ X) (g : W ⟶ Z)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (m n : ℤ) (h : n < m) :
    IsIso ((pushFunctor j g n).map (prefixProject K m)) := by
  let z : pushGroup j g (Hyper.Terms.window K ⊥ ⊤) n ⟶ pushGroup j g (prefixTo K m) n :=
    (pushFunctor j g n).map (upperCut K m).g
  let _ : IsIso z :=
    mapped_prefix_edge (direct g.lift.σ) (pull j) K m n h
  erw [prefixProject,Functor.map_comp]
  exact ((pushFunctor j g n).mapIso (wholeWindow K).symm ≪≫ asIso z).isIso_hom
end Oka.Grauert.AnalyticSpace.Cohomology

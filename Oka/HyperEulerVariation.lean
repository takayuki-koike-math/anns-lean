module

public import Oka.HyperFibreEuler

/-! The Euler characteristic is constant on a neighbourhood of each point with termwise flatness along its fibre. No flatness hypothesis is used at the other fibres. -/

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
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open CurveSelection
variable (b' : ∀ z i, FlatAlong f.lift (K.obj.X i) z X.scalars)
open Hyper.Numeric
open AnalyticSpace.Cohomology.Double

include t

theorem fibreChi_range (r u : ℤ) (e : fibreDegrees f K y ⊆ Set.Icc r u) :
    fibreChi f K y = Numeric.euler r u (fibreSize f K y) := by
  unfold fibreChi Numeric.euler
  apply weightSum_eq
  intro i b
  have g : i ∉ fibreDegrees f K y := fun h => b (Finset.mem_Icc.mpr (e h))
  rw [fibreDegrees_eq t] at g
  exact Int.ofNat_eq_zero.mpr (not_not.mp g)

include a in
theorem fibreChi_near : ∀ᶠ z in 𝓝 y, fibreChi f K z = fibreChi f K y := by
  obtain ⟨r,b⟩ := K.property
  obtain ⟨u,h⟩ := (fibreDegrees_finite t y).bddAbove
  have d : fibreDegrees f K y ⊆ Set.Icc r u := by
    intro i e
    exact ⟨le_of_not_gt fun g => e (fibre_below f K r y g),h e⟩
  have k : fibreSize f K y (u+1) = 0 := by
    by_contra t'
    have v : u+1 ∈ fibreDegrees f K y := (fibreDegrees_eq t y).symm ▸ t'
    have := h v
    omega
  filter_upwards [near_morse t a r,degrees_near t a] with z e l
  rw [fibreChi_range t r u (l.trans d),fibreChi_range t r u d]
  exact (e.euler k).symm

include b'

theorem fibreChi_locally_constant : IsLocallyConstant (fibreChi f K) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun z => fibreChi_near t (b' z)

theorem fibreChi_constant [PreconnectedSpace Y] (z w : Y) :
    fibreChi f K z = fibreChi f K w :=
  (fibreChi_locally_constant t b').apply_eq_of_preconnectedSpace z w
end Oka.Grauert.AnalyticSpace.Cohomology

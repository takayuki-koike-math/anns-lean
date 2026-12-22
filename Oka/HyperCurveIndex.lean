module

public import Oka.HyperCurveFlat
public import Oka.HyperFibreLower
public import Oka.HyperMorse
public import Oka.CurveIndex

/-! Curve jump formula in every integer degree and the resulting Morse inequalities between the central fibre and the vector of generic ranks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
open BaseChange ComplexStalk StalkModule
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas}
variable {y : ofReduced c.atlas} (s : IsPullback j g f (pointIn y))
open Hyper.Exchange ResidueRank FibreMap
open scoped Topology
attribute [local instance] DerivedSections.additive
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Projection.pull_additive Projection.image_additive
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable (r : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y))
variable (p : ∀ i, ProperSupport f.base (K.obj.X i)) (l : ∀ i, Coherent X.R (K.obj.X i))
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open Hyper.Numeric
variable (d₀ : ℤ) [K.obj.IsStrictlyGE d₀]

def curveRank (f : X ⟶ ofReduced c.atlas)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (z : ofReduced c.atlas) (n : ℤ) :=
  Curve.rank c (originalGroup f K n) z

def curveExcess (f : X ⟶ ofReduced c.atlas)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (z : ofReduced c.atlas) (n : ℤ) :=
  Curve.defect c (originalGroup f K (n+1)) z

include p l

theorem curve_source_rank (z : ofReduced c.atlas) (n : ℤ) :
    specialSource f K z n = curveRank c f K z n + curveExcess c f K z (n-1) := by
  unfold curveExcess
  rw [sub_add_cancel]
  exact (LocalRank.curve_size c (originalGroup f K n) z).trans
    (Curve.size_eq_rank_add_defect c (original_coherent f K p l n) z)

theorem curve_rank_local (n : ℤ) : IsLocallyConstant (fun z => curveRank c f K z n) :=
  Curve.rank_locally_constant c (original_coherent f K p l n)

include a

theorem curve_jump_formula (n : ℤ) :
    fibreSize f K y n = curveRank c f K y n +
      curveExcess c f K y (n-1) + curveExcess c f K y n := by
  rw [curve_flat_formula c K p l a,curve_source_rank c K p l]
  rfl

theorem curve_excess_before {n : ℤ} (e : n < d₀) : curveExcess c f K y n = 0 := by
  have h := fibre_size_below p l d₀ y e
  rw [curve_jump_formula c K p l a] at h
  exact (Nat.add_eq_zero_iff.mp h).2

theorem curve_morse : Morse d₀ (fibreSize f K y) (curveRank c f K y) :=
  ⟨curveExcess c f K y,fun _ h => curve_excess_before c K p l a d₀ h,
    fun n _ => curve_jump_formula c K p l a n⟩
end Oka.Grauert.AnalyticSpace.Cohomology

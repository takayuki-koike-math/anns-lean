module

public import Oka.HyperCurveSpecial
public import Oka.HyperSpecialNumbers
public import Oka.HyperFibreFinite

/-! The rank of specialization, its nullity, and the size and excess of fibre hypercohomology over a curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 107000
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

include r in
theorem curve_special_rank (n : ℤ) :
    specialRank f K y n = specialSource f K y n :=
  LinearMap.finrank_range_of_inj (curve_special_exact c K r n).inj

include p l r

theorem curve_fibre_size (n : ℤ) :
    fibreSize f K y n = specialSource f K y n + Curve.defect c (originalGroup f K (n+1)) y :=
  let _ := fibre_finite_each p l y n
  (curve_special_exact c K r n).dimension

theorem curve_fibre_bound (n : ℤ) : specialSource f K y n ≤ fibreSize f K y n :=
  (Nat.le_add_right _ _).trans_eq (curve_fibre_size c K r p l n).symm

theorem curve_special_defect (n : ℤ) :
    specialDefect f K y n = Curve.defect c (originalGroup f K (n+1)) y := by
  have t := special_balance p l y n
  rw [curve_fibre_size c K r p l,curve_special_rank c K r,add_comm] at t
  exact Nat.add_left_cancel t

theorem curve_special_kernel (n : ℤ) : specialKernel f K y n = 0 := by
  have t := special_nullity p l y n
  rw [curve_special_rank c K r] at t
  exact Nat.add_left_cancel (t.trans (Nat.add_zero _).symm)
end Oka.Grauert.AnalyticSpace.Cohomology

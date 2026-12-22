module

public import Oka.CurveSelectBoundary
public import Oka.SmoothLocusComponents
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Field

/-! A normal one-dimensional analytic germ is regular and admits an honest one-coordinate chart inside every prescribed open neighborhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

theorem valuation {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [IsIntegrallyClosed R] (h : ringKrullDim R = 1) :
    IsDiscreteValuationRing R := by
  have b : ¬ IsField R := fun a => one_ne_zero (h.symm.trans (ringKrullDim_eq_zero_of_isField a))
  have t : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [h,Nat.cast_one])
  apply ((IsDiscreteValuationRing.TFAE R b).out 4 1).mp
  refine ⟨inferInstance,IsLocalRing.maximalIdeal R,⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp b,
    inferInstance⟩,?_⟩
  intro I e
  exact IsLocalRing.eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp t I e.1 e.2)

theorem NormalPoint.regular (h : NormalPoint X p) : IsRegularLocalRing (X.LocalRing p) := by
  let _ := h.domain p
  let _ := h.normal p
  let _ := valuation h.krull
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,
    IsLocalRing.finrank_CotangentSpace_eq_one,h.krull,Nat.cast_one]

theorem NormalPoint.chart (h : NormalPoint X p) (a : p ∈ U) :
    ∃ D : Opens X, p ∈ D ∧ D ≤ U ∧ Nonempty (Coordinate.Patch (onOpen X.A D) (Fin 1)) := by
  obtain ⟨D,y,k,d,⟨t⟩⟩ := Normalize.patch_inside ((SmoothLocus.criterion p).mp h.regular).2 a
  have e : d = 1 := by
    have s := SmoothLocus.chart_dimension (X := X) t ⟨p,y⟩
    rw [Fintype.card_fin] at s
    exact Nat.cast_injective (R := WithBot ℕ∞) (s.symm.trans (h.dim.trans Nat.cast_one.symm))
  subst d
  exact ⟨D,y,k,⟨t⟩⟩
end Oka.Grauert.AnalyticSpace.CurveSelection

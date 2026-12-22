module

public import ANNS.ChapterIII.SystemGenericValue
public import ANNS.ChapterIII.AxisGlobalDivisor
public import ANNS.ChapterIII.CuspOrders
public import ANNS.ChapterIII.ContinuousLelongZero

/-! # ANNS III.2.104. The maximal ideal of the plane has number one at the origin and zero elsewhere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}


namespace IsolatedPole

open Atlas.Potential Siu
open PlaneCusp
open Restriction.Axes (surface)
open Plurisubharmonic.PotentialCurrent (HasAt SmoothAtCurrent ContinuousAtCurrent)


def coords (i : Fin 2) (z : plane.space) : ℂ := z i
def weight := system coords

theorem values : SystemValues (R := plane) axisFunction coords :=
  fun i z ↦ Atlas.value (Node.coord i) z

theorem nonzero : SystemRegular (R := plane) axisFunction := by
  intro x
  exact ⟨0,(regular_section Node.A.manifold (axisFunction 0)).mpr (Restriction.Axes.regular 0) x⟩

theorem valid : Atlas.Potential.Valid Node.A.manifold.chart.atlas ⊤ weight :=
  values.valid (h := Node.A.manifold) surface nonzero

def modelCurrent := currentOfSystem Node.A.manifold surface values nonzero

theorem value_at (z : H 2) :
    weight z = if z = 0 then ⊥ else ↑(Real.log (‖z 0‖^2 + ‖z 1‖^2)) := by
  by_cases h : z = 0
  · rw [ite_eq_left h]
    exact (system_pole coords z).mpr (fun _ ↦ by rw [h]; rfl)
  have hn : Poles.sumSq (fun i ↦ coords i z) ≠ 0 :=
    fun e ↦ h (funext (Poles.sumSq_zero.mp e))
  rw [ite_eq_right h,weight,system,Poles.potential,ite_eq_right hn,Poles.sumSq,Fin.sum_univ_two]
  rfl

theorem order_origin_axis (i : Fin 2) :
    pointOrder (germAt plane (U := ⊤) (x := origin) trivial (axisFunction i)) = 1 := by
  fin_cases i
  · exact Surface.Panel.first_order
  exact Surface.Cusp.second_order

theorem one_origin : currentNumber modelCurrent origin = 1 := by
  rw [modelCurrent,system_current_number (h := Node.A.manifold),orderMin]
  simp only [order_origin_axis,ciInf_const,ENat.toNat_one,Nat.cast_one]

theorem zero_away {z : H 2} (hz : z ≠ 0) : currentNumber modelCurrent z = 0 := by
  have hr : 0 ≤ currentNumber modelCurrent z := number_nonneg surface (by decide) modelCurrent _
  refine le_antisymm (le_of_not_gt ?_) hr
  intro he
  change 0 < currentNumber (Atlas.Potential.ddc valid) z at he
  rw [number_ddc surface (by decide)] at he
  have hh : weight z = ⊥ := lelong_pole surface (by decide) valid trivial he
  rw [value_at,ite_eq_right hz] at hh
  exact WithBot.coe_ne_bot hh

end IsolatedPole

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

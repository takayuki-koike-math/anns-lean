module

public import ANNS.ChapterIII.DolbeaultChartWords
public import ANNS.ChapterIII.TestInclusion

/-! # ANNS III.2.120. Agreement with the local action on test columns -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

abbrev RTest (Ω : Opens (H m)) := ANNS.TestFunctions.Space (realDomain Ω)

def multiplier (φ : RTest Ω) := includeTest Ω (inComplex Ω φ)

theorem multiplier_apply (φ : RTest Ω) (y : Model m) :
    (multiplier φ).val (Paired.join m y) = φ y := by
  change φ ((Paired.join m).symm (Paired.join m y)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem multiplier_deriv (φ : RTest Ω) (i : Fin (m*2)) :
    derivR i (multiplier φ) = multiplier (directionTest i φ) := by
  rw [multiplier,multiplier,inComplex_dir]
  exact (includeTest_direction _ _).symm

theorem effect_apply (l : RSlot m r p q) (S T : First Ω r) (u : Column Ω r)
    (φ : RTest Ω) (y : Model m) :
    entryR l (S.sq T (scale (multiplier φ) u)) y = effect l S T u φ y := by
  rw [First.sq_scale]
  simp only [entryR,map_add,map_sum,value_scale,map_smul,smul_eq_mul,multiplier_deriv,
    multiplier_apply]
  have hd (i : Fin (m*2)) (f : RTest Ω) :
      ⇑(directionTest i f) = ANNS.EllipticLocal.diff [i] f := directionTest_apply i f
  simp only [hd,effect,entryR,mul_comm]
  rfl

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

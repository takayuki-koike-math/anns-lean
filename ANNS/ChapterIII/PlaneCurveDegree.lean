module

public import ANNS.ChapterIII.PlaneCurveLineDivisor
public import ANNS.ChapterIII.PlaneCurveTransverse
public import ANNS.ChapterIII.SurfaceFullSymmetry

/-! # ANNS Exercise III.3. The normalization H squared equals one and the degree of a hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

local instance compact : CompactSpace R.space := (standard_manifold 2).2.2
theorem pure : PureDim R 2 := (standard_manifold 2).2.1

abbrev res := resolver manifold pure
abbrev degree := linePair manifold pure res

def cycle (D : Weil.Divisor R) : Cycle R :=
  ⟨D,show IsCompact (Weil.support D) from (Weil.support_closed D).isCompact⟩

def testLine (i : Ind) (k : Fin 2) : Cycle R :=
  unitCycle (linePrime i k) (linePrime i k).closed.isCompact

theorem test_class (i : Ind) (k : Fin 2) :
    lineOf manifold (testLine i k).val = hpClass := prime_class _ _

theorem symmetry (D E : Cycle R) :
    degree D (lineOf manifold E.val) = degree E (lineOf manifold D.val) :=
  divisorPair_symm (X:=ambient) (A:=standard 2) (pureStd 2) D E

theorem h_squared (i : Ind) : degree (testLine i 0) hpClass = 1 := by
  have e := prime_transverse manifold pure res (linePrime i 0) (linePrime i 1)
    (linePrime i 0).closed.isCompact (transverse i)
  change degree (testLine i 0) (lineOf manifold (testLine i 1).val) =
    ((line (i.succAbove 0) ∩ line (i.succAbove 1)).ncard : ℤ) at e
  rwa [test_class,line_meet,ncard_singleton,Int.natCast_one] at e

namespace Equation

variable (f : Equation d)

theorem degree_eq : degree (cycle f.weil) hpClass = (d : ℤ) := by
  have h := symmetry (cycle f.weil) (testLine 0 0)
  change degree (cycle f.weil) (lineOf manifold (testLine 0 0).val) =
    degree (testLine 0 0) (lineOf manifold f.weil) at h
  rw [test_class,f.line_class,map_nsmul,h_squared,nsmul_eq_mul,mul_one] at h
  exact h

theorem degree_sum (hr : Intersection.Reduced f.weil) :
    ∑ P ∈ active f.weil (cycle f.weil).compact,componentDegree manifold pure res P hpClass =
      (d : ℤ) := by
  rw [← f.degree_eq,linePair_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have e : (cycle f.weil).val.val P = 1 := hr P ((mem_active _ _ P).mp hP)
  rw [e,one_mul]

theorem self : degree (cycle f.weil) (lineOf manifold f.weil) = (d : ℤ)^2 := by
  rw [f.line_class,map_nsmul,f.degree_eq,nsmul_eq_mul,sq]

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

module

public import ANNS.ChapterIII.PrincipalPointReduction

/-! # ANNS III.2.71–72. The reduced exceptional ideal and cancellation by its powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {n m k : ℕ} {I : DefiningIdeal R} {J : DefiningIdeal M.object}
variable (c : Center M p n)
variable [T2Space X] [SecondCountableTopology X]

theorem exceptional_maximal (y : c.space) (hy : y ∈ c.divisor) :
    Ideal.map (Pullback.sharp c.morphism y)
      (maximalIdeal (LocalRing M.object (c.morphism.val.base y))) =
      (vanishing c.atlas.object c.divisor).atPoint y := by
  have e : c.morphism.val.base y = p := hy
  have b : (vanishing M.object {p}).atPoint (c.morphism.val.base y) =
      maximalIdeal (LocalRing M.object (c.morphism.val.base y)) := by rw [e,point_stalk]
  have ha : FullInitial c (vanishing M.object {p}) 1 :=
    full_maximal c (by rw [point_stalk,pow_one])
  have hp := exceptional_stalk c ha y hy
  rwa [extended_stalk,b,pow_one] at hp

theorem exceptional_of_reduction (a : ReducesPower (J.atPoint p) m)
    (y : c.space) (hy : y ∈ c.divisor) :
    (extendIdeal c.morphism J).atPoint y =
      (vanishing c.atlas.object c.divisor).atPoint y ^ m := by
  have := Components.domain (c.manifold.chart y)
  have e : c.morphism.val.base y = p := hy
  have h : ReducesPower (J.atPoint (c.morphism.val.base y)) m := by rwa [e]
  have b := map_bounds h (Pullback.sharp c.morphism y)
  rw [exceptional_maximal c y hy] at b
  rw [extended_stalk]
  exact equality_of_principal (fiber_generator c y)
    (nonzero_stalk (invertible_hypersurface (simple_fiber c).1.1) y) b.1 b.2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

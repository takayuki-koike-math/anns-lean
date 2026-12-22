module

public import ANNS.ChapterIII.CurveStalkOrder
public import ANNS.ChapterIII.CurveOrders
public import ANNS.ChapterIII.OrderUnits
public import ANNS.ChapterIII.LineSectionClass

/-! # ANNS v1.2 p.517, III.2.178. The Weil coefficient of a regular family is its local order -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open Atlas AnalyticGeometry LocalCoordinates
open QuotientCoherence (germAt)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    {i x : X} {U : Opens X}

open AnalyticGeometry.CurveIndex
open Descent Descent.Frame
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

variable {R : LocRingSpC} (h : IsComplexManifold R) (d : PureDim R 1)
    {G : Along.Family R} (hg : Cartier.RegularFamily G) (y : R.space)

/-- On a curve there is only one stalk over the prime component {y}. -/
theorem exponent_point :
    Along.exponent (CurveIndex.point h d y).val G = pointOrder (G.germ y) := by
  have hI : (vanishing R {y}).atPoint y = IsLocalRing.maximalIdeal (LocalRing R y) :=
    Dimension.point_ideal y
  change (⨅ x ∈ ({y} : Set R.space), VanishingOrder.order
    ((vanishing R {y}).atPoint x) (G.germ x)) = _
  simp only [mem_singleton_iff,iInf_iInf_eq_left,hI,pointOrder]

include h d hg in
theorem point_finite : pointOrder (G.germ y) ≠ ⊤ := by
  rw [← exponent_point h d (G:=G) y]
  exact Principal.exponent_finite h (Cartier.ne_of_regular hg) _

theorem family_order :
    CurveIndex.order h d (Cartier.toWeil h (Cartier.ofFamily hg)) y =
      ((pointOrder (G.germ y)).toNat : ℤ) := by
  rw [Cartier.toWeil_family]
  change ((Along.exponent (CurveIndex.point h d y).val G).toNat : ℤ) = _
  rw [exponent_point]

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

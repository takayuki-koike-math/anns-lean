module

public import ANNS.ChapterIII.PrimeBlowup
public import ANNS.ChapterIII.AxisDivisor

/-! # ANNS III.2.70. In the plane a line has exceptional coefficient one, the reduced cusp has coefficient two. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

namespace Plane

open PlaneCusp Principal Oka.HolGerm
open scoped Weierstrass

theorem dim : Node.A.manifold.chart.dimension PlaneCusp.origin = 1+1 :=
  Node.A.manifold.chart.dimension_iff.mpr (Node.A.modeledAt PlaneCusp.origin)

abbrev sigma := PointBlowup.blowdown Node.A.manifold dim
abbrev exc := exceptional Node.A.manifold dim
abbrev totalD := pointTotal Node.A.manifold dim
abbrev strictD := pointStrict Node.A.manifold dim

theorem cusp :
    totalD (single divisorC) = strictD (single divisorC) + (2 : ℤ) • single exc := by
  have ht := global_transform Node.A.manifold dim regular_equation
  rw [divisor_cusp] at ht
  have he : pointOrder (germAt plane (show PlaneCusp.origin ∈ (⊤ : Opens plane.space)
      from trivial) equation) = 2 := order_origin
  rw [he] at ht
  exact ht

theorem line_order :
    pointOrder (germAt plane (show PlaneCusp.origin ∈ (⊤ : Opens plane.space)
      from trivial) (axisFunction 1)) = 1 := by
  rw [← pointOrder_equiv Node.center]
  change pointOrder (Node.center (Node.parameter 0 1)) = 1
  rw [Node.center_parameter]
  apply le_antisymm
  · have h := pointOrder_le_radial (Oka.Grauert.Coordinate.variableAt (1 : Fin 2)) direction
    rw [← vertical_order,vertical_y,tau_order] at h
    exact h
  rw [Order.one_le_iff_pos,pos_iff_ne_zero,ne_eq,pointOrder_zero,isUnit_iff_value_ne_zero,
    not_ne_iff]
  rfl

theorem line :
    totalD (single (axisPrime 1)) = strictD (single (axisPrime 1)) + single exc := by
  have ht := global_transform Node.A.manifold dim (axis_regular 1)
  rw [divisor_axis,line_order,show ((1 : ℕ∞).toNat : ℤ) = 1 from rfl,one_smul] at ht
  exact ht

theorem punctured_line (i : Fin 2) :
    sigma.val.base ⁻¹' Node.axis i = strict sigma {PlaneCusp.origin} (Node.axis i) ∪ exc.val ∧
      strict sigma {PlaneCusp.origin} (Node.axis i) ⊂ sigma.val.base ⁻¹' Node.axis i :=
  prime_inverse Node.A.manifold dim le_rfl (axisPrime i) rfl

end Plane

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.IntersectionLinear

/-! # ANNS III.2.144. Intersection of a compactly supported cycle with a line bundle or divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

variable (h : IsComplexManifold R) (b : PureDim R 2) (r : Resolver R)

def primeBranch (P : Component R) (hc : IsCompact P.val) : Branch R :=
  Branch.fromSource (r P hc) (example_2_31_i h) P.property.1 P.property.2.1 hc (dim_prime h b P)

def componentDegree (P : Component R) : Picard.Classes R →+ ℤ :=
  if hc : IsCompact P.val then (primeBranch h b r P hc).degree else 0

def linePair : Cycle R →+ Picard.Classes R →+ ℤ :=
  linearExtension (componentDegree h b r)

theorem linePair_prime (P : Component R) (hc : IsCompact P.val) :
    linePair h b r (unitCycle P hc) = (primeBranch h b r P hc).degree := by
  rw [linePair,linearExtension_prime,componentDegree,dite_eq_left hc]

def evaluateAt (L : Picard.Classes R) : (Picard.Classes R →+ ℤ) →+ ℤ where
  toFun f := f L
  map_zero' := rfl
  map_add' _ _ := rfl

theorem linePair_sum (D : Cycle R) (L : Picard.Classes R) :
    linePair h b r D L = ∑ P ∈ active D.val D.compact,
      D.val.val P * componentDegree h b r P L := by
  change evaluateAt L (∑ P ∈ active D.val D.compact,D.val.val P • componentDegree h b r P) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
  rfl

def pair : Cycle R →+ Weil.Divisor R →+ ℤ where
  toFun D := (linePair h b r D).comp (lineOf h)
  map_zero' := by rw [map_zero]; rfl
  map_add' D E := by rw [map_add]; rfl

/-- Place the compactly supported argument first when the second support is compact. -/
def pairRight (D : Weil.Divisor R) : Cycle R →+ ℤ where
  toFun E := pair h b r E D
  map_zero' := by rw [map_zero]; rfl
  map_add' E F := by rw [map_add]; rfl

theorem definition_2_144 (D : Cycle R) (E : Weil.Divisor R) :
    pair h b r D E = ∑ P ∈ active D.val D.compact,
      D.val.val P * componentDegree h b r P (lineOf h E) :=
  linePair_sum h b r D (lineOf h E)

theorem pair_prime (P : Component R) (hc : IsCompact P.val) (E : Weil.Divisor R) :
    pair h b r (unitCycle P hc) E = (primeBranch h b r P hc).degree (lineOf h E) :=
  DFunLike.congr_fun (linePair_prime h b r P hc) _

theorem pairRight_eq (D : Weil.Divisor R) (E : Cycle R) :
    pairRight h b r D E = pair h b r E D := rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection
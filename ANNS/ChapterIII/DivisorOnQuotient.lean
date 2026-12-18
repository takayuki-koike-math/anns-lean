module

public import ANNS.ChapterIII.DivisorOnOpen

/-! # ANNS III.2.64. Formula for any local presentation f = a/b with no global numerator or denominator required -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

open Fractions
open scoped nonZeroDivisors

theorem inside_section {s : Sections R.space U} (hs : Regular R s) :
    Cartier.principal (R.restrict U) ⊤ (inside R U (liftUnit hs)) =
      Cartier.ofFamily (F := onOpen R s)
        (show Cartier.RegularFamily (onOpen R s) from fun p ↦ by
          rw [stalkOn_eq]; exact regular_map (stalkOn R p) (hs p)) := by
  apply Cartier.ext
  intro p
  change Cartier.cl _ (atUnit (R.restrict U) (U := ⊤) ⟨p,trivial⟩ (inside R U _)) = _
  change Cartier.cl _ (unitTransport (stalkOn R p) (atUnit R (show U from p) _)) = _
  rw [at_lift,transport_unitOf]
  apply congrArg (Cartier.cl _)
  apply Units.ext
  exact congrArg (embed _) (stalkOn_eq s p).symm

theorem divisorOn_section (h : IsComplexManifold R) {s : Sections R.space U}
    (hs : Regular R s) :
    divisorOn h (liftUnit hs) = zeroDivisor (example_2_3_open h U) (onOpen_ne h hs) := by
  rw [divisorOn,divisor,inside_section,Cartier.toWeil_family]

theorem divisorOn_quotient (h : IsComplexManifold R) {a b : Sections R.space U}
    (ha : Regular R a) (hb : Regular R b) (P : PrimeSet (R.restrict U)) :
    (divisorOn h (liftUnit ha / liftUnit hb)).val P =
      ((exponent P.val (onOpen R a)).toNat : ℤ) - (exponent P.val (onOpen R b)).toNat := by
  rw [divisorOn_div,divisorOn_section,divisorOn_section]
  rfl

theorem quotient_around (h : IsComplexManifold R) (f : (M R U)ˣ) (x : U) :
    ∃ (V : Opens R.space) (_ : x.val ∈ V) (i : V ≤ U) (a b : Sections R.space V)
      (ha : Regular R a) (hb : Regular R b), resUnit i f = liftUnit ha / liftUnit hb ∧
        divisorOn h (resUnit i f) = zeroDivisor (example_2_3_open h V) (onOpen_ne h ha) -
          zeroDivisor (example_2_3_open h V) (onOpen_ne h hb) := by
  obtain ⟨V,hx,i,a,b,ha,hb,he⟩ := local_unit f x
  have e : resUnit i f = liftUnit ha / liftUnit hb := by
    apply unit_ext
    intro p
    rw [atUnit_res,map_div,at_lift,at_lift]
    exact he p
  exact ⟨V,hx,i,a,b,ha,hb,e,by rw [e,divisorOn_div,divisorOn_section,divisorOn_section]⟩

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

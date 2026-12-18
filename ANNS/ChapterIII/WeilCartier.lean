module

public import ANNS.ChapterIII.WeilComparison

/-! # ANNS III.2.67. The Cartier–Weil group isomorphism, also for disconnected manifolds -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

open Principal Along

def equations (h : IsComplexManifold R) (L : Weil.Divisor R) : Pair R where
  num := positiveEquations h L
  den := positiveEquations h (-L)
  regNum := regular_of_ne h (product_ne h L)
  regDen := regular_of_ne h (product_ne h (-L))

def ofWeil (h : IsComplexManifold R) (L : Weil.Divisor R) : Divisor R :=
  (equations h L).divisor

theorem toWeil_ofWeil (h : IsComplexManifold R) (L : Weil.Divisor R) :
    toWeil h (ofWeil h L) = L :=
  ((equations h L).presents.toWeil_eq h).trans (recover_signed h L)

theorem ofWeil_toWeil (h : IsComplexManifold R) (D : Divisor R) :
    ofWeil h (toWeil h D) = D :=
  toWeil_injective h (toWeil_ofWeil h _)

/-- Cartier classes are written multiplicatively, Weil divisors additively. -/
def weilEquiv (h : IsComplexManifold R) : Divisor R ≃* Multiplicative (Weil.Divisor R) where
  toFun D := Multiplicative.ofAdd (toWeil h D)
  invFun L := ofWeil h L.toAdd
  left_inv := ofWeil_toWeil h
  right_inv L := congrArg Multiplicative.ofAdd (toWeil_ofWeil h L.toAdd)
  map_mul' D E := congrArg Multiplicative.ofAdd (toWeil_mul h D E)

theorem toWeil_family (h : IsComplexManifold R) {F : Family R} (hf : RegularFamily F) :
    toWeil h (ofFamily hf) = zeroDivisor h (ne_of_regular hf) := by
  let P : Pair R := ⟨F.mul F,F,fun x ↦ mul_mem (hf x) (hf x),hf⟩
  have hp : P.Presents (ofFamily hf) := by
    intro x
    change positive (show F.germ x * F.germ x ∈ (LocalRing R x)⁰ from mul_mem (hf x) (hf x)) /
      positive (hf x) = positive (hf x)
    rw [positive_mul (hf x) (hf x),mul_div_cancel_right]
  rw [hp.toWeil_eq h]
  change zeroDivisor h (mul_ne h (ne_of_regular hf) (ne_of_regular hf)) -
    zeroDivisor h (ne_of_regular hf) = _
  rw [zeroDivisor_mul h (ne_of_regular hf) (ne_of_regular hf),add_sub_cancel_right]

theorem ofWeil_effective (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L) :
    ofWeil h L = ofFamily (regular_of_ne h (product_ne h L)) := by
  apply toWeil_injective h
  rw [toWeil_ofWeil,toWeil_family]
  exact (recover_effective h hl).symm

theorem effective_compare (h : IsComplexManifold R) (D : Divisor R) :
    Effective D ↔ Weil.Effective (toWeil h D) := by
  constructor
  · intro hd
    obtain ⟨P,hp,_⟩ := decompose h D
    rw [hp.toWeil_eq h]
    apply (dvd_iff h (ne_of_regular P.regDen) (ne_of_regular P.regNum)).mp
    intro x
    have he := (fraction_class (P.regNum x) (P.regDen x)).trans (hp x)
    obtain ⟨a,ha⟩ := effective_at hd x
    exact (hol_iff (P.regDen x) (fraction_spec (P.regNum x) (P.regDen x))).mp
      (holomorphic_of_positive a.property (he.trans ha.symm))
  intro hl
  rw [← ofWeil_toWeil h D,ofWeil_effective h hl]
  exact effective_family _

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

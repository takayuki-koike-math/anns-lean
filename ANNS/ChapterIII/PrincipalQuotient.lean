module

public import ANNS.ChapterIII.PrincipalMap

/-! # ANNS III.2.64. Zero divisor of a section, local quotients and the formula for a pole -/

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

theorem regular_global {s : Sections R.space ⊤} (hs : Regular R s) :
    Cartier.RegularFamily (Family.ofSection R s) :=
  fun x ↦ hs ⟨x,trivial⟩

theorem principal_family {s : Sections R.space ⊤} (hs : Regular R s) :
    Cartier.principal R ⊤ (liftUnit hs) = Cartier.ofFamily (regular_global hs) := by
  apply Cartier.ext
  intro x
  exact congrArg (Cartier.cl _) (at_lift hs ⟨x,trivial⟩)

theorem divisor_section (h : IsComplexManifold R) {s : Sections R.space ⊤}
    (hs : Regular R s) :
    divisor h (liftUnit hs) = zeroDivisor h (Cartier.ne_of_regular (regular_global hs)) := by
  rw [divisor,principal_family,Cartier.toWeil_family]

theorem definition_2_64 (h : IsComplexManifold R) {s t : Sections R.space ⊤}
    (hs : Regular R s) (ht : Regular R t) (P : PrimeSet R) :
    (divisor h (liftUnit hs / liftUnit ht)).val P =
      ((ord R P.val s).toNat : ℤ) - (ord R P.val t).toNat := by
  rw [divisor_div,divisor_section,divisor_section]
  rfl

theorem quotient_pole (h : IsComplexManifold R) {s t : Sections R.space ⊤}
    (hs : Regular R s) (ht : Regular R t) (P : PrimeSet R) :
    Pole (divisor h (liftUnit hs / liftUnit ht)) P m ↔
      0 < m ∧ (ord R P.val t).toNat = (ord R P.val s).toNat + m := by
  rw [Pole,definition_2_64]
  omega

theorem quotient_holomorphic {s t : Sections R.space U} (hs : Regular R s) (ht : Regular R t) :
    Holomorphic (liftUnit hs / liftUnit ht).val ↔ t ∣ s := by
  have he : (liftUnit hs / liftUnit ht).val * incl R U t = incl R U s :=
    congrArg Units.val (div_mul_cancel (liftUnit hs) (liftUnit ht))
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,incl_injective R U (by rw [mul_comm t,map_mul,hc,he])⟩
  rintro ⟨c,hc⟩
  exact ⟨c,((unit_incl _).mpr ht).mul_left_inj.mp (by rw [he,← map_mul,mul_comm c,hc])⟩

theorem analytic_divisibility (h : IsComplexManifold R) {s t : Sections R.space ⊤}
    (hs : Regular R s) (ht : Regular R t) :
    t ∣ s ↔ ∀ P : PrimeSet R, ord R P.val t ≤ ord R P.val s := by
  rw [← quotient_holomorphic hs ht,← no_poles h,divisor_div,divisor_section,divisor_section]
  apply forall_congr'
  intro P
  exact sub_nonneg.trans (order_le h _ _ P)

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

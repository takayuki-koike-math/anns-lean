module

public import ANNS.ChapterIII.CartierDecomposition
public import ANNS.ChapterIII.CartierGluing

/-! # ANNS III.2.67. The effective class of a regular family and differences of such classes -/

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

variable {F G : Family R} {P Q' : Pair R} {D E : Divisor R}

def RegularFamily (F : Family R) := ∀ x, F.germ x ∈ (LocalRing R x)⁰

theorem regular_of_ne (h : IsComplexManifold R) (hf : NonvanishingGerms F) : RegularFamily F := by
  intro x
  let := ((corollary_2_5 h).2 x).2.1
  exact mem_nonZeroDivisors_of_ne_zero (hf x)

theorem ne_of_regular (hf : RegularFamily F) : NonvanishingGerms F :=
  fun x ↦ nonZeroDivisors.ne_zero (hf x)

theorem regular_rep (hf : RegularFamily F) {s : Sections R.space U}
    (hs : ∀ p : U, Associated (F.germ p.val) (germAt R p.property s)) : Regular R s := by
  intro p
  rw [← invertible_iff]
  exact ((hs p).map (embed _)).isUnit (invertible_iff.mpr (hf _))

theorem local_positive (hf : RegularFamily F) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (s : Sections R.space U) (hs : Regular R s),
      ∀ p : U, classAt R p (liftUnit hs) = positive (hf p.val) := by
  obtain ⟨U,hx,s,he⟩ := F.local_eq x
  have hs := regular_rep hf he
  refine ⟨U,hx,s,hs,fun p ↦ ?_⟩
  change cl _ (atUnit R p (liftUnit hs)) = _
  rw [at_lift]
  exact (same_positive (hs p) (hf p.val)).mpr (he p).symm

def ofFamily (hf : RegularFamily F) : Divisor R :=
  ⟨fun p ↦ positive (hf p.val),fun p ↦ by
    obtain ⟨U,hx,s,hs,e⟩ := local_positive hf p.val
    exact ⟨U,hx,homOfLE le_top,liftUnit hs,e⟩⟩

theorem effective_family (hf : RegularFamily F) : Effective (ofFamily hf) :=
  fun x ↦ by
    obtain ⟨U,hx,s,hs,e⟩ := local_positive hf x
    exact ⟨U,hx,s,hs,defines_iff.mpr e⟩

def Pair.divisor (P : Pair R) : Divisor R := ofFamily P.regNum / ofFamily P.regDen

theorem Pair.presents_iff : P.Presents D ↔ P.divisor = D :=
  ⟨fun he ↦ ext he,fun e x ↦ congrArg (value R x) e⟩

theorem Pair.presents (P : Pair R) : P.Presents P.divisor := Pair.presents_iff.mpr rfl

def Pair.mul (P B : Pair R) : Pair R where
  num := P.num.mul B.num
  den := P.den.mul B.den
  regNum x := mul_mem (P.regNum x) (B.regNum x)
  regDen x := mul_mem (P.regDen x) (B.regDen x)

theorem Pair.Presents.mul (hp : P.Presents D) (hq : Q'.Presents E) : (P.mul Q').Presents (D*E) := by
  intro x
  rw [map_mul,← hp,← hq,Pair.classAt,Pair.classAt,Pair.classAt]
  exact (congrArg₂ (· / ·) (positive_mul (P.regNum x) (Q'.regNum x))
    (positive_mul (P.regDen x) (Q'.regDen x))).trans (div_mul_div_comm
      (positive (P.regNum x)) (positive (P.regDen x)) (positive (Q'.regNum x))
      (positive (Q'.regDen x))).symm

theorem Pair.same :
    P.divisor = Q'.divisor ↔ ∀ x, Associated (P.num.germ x * Q'.den.germ x)
      (Q'.num.germ x * P.den.germ x) := by
  rw [← Pair.presents_iff]
  exact forall_congr' fun x ↦ fraction_compare (P.regNum x) (P.regDen x) (Q'.regNum x) (Q'.regDen x)

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

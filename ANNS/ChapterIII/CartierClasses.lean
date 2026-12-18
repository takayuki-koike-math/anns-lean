module

public import ANNS.ChapterIII.LocalCancellation
public import ANNS.ChapterIII.FractionStalk

/-! # ANNS III.2.67. Local meromorphic units modulo holomorphic units -/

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

abbrev Class (S : Type) [CommRing S] := (FractionRing S)ˣ ⧸ (unitMap S).range
abbrev cl (S : Type) [CommRing S] := QuotientGroup.mk' (unitMap S).range

variable {S : Type} [CommRing S] {a b c d : S} {u v : (FractionRing S)ˣ}

theorem class_eq : cl S u = cl S v ↔ u / v ∈ (unitMap S).range :=
  QuotientGroup.eq_iff_div_mem

theorem trivial_iff : cl S u = 1 ↔ u ∈ (unitMap S).range :=
  QuotientGroup.eq_one_iff u

def positive (ha : a ∈ S⁰) : Class S := cl S (unitOf ha)

theorem positive_mul (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    positive (show a*b ∈ S⁰ from mul_mem ha hb) = positive ha * positive hb := by
  rw [positive,positive,positive,← map_mul]
  exact congrArg (cl S) (Units.ext (map_mul (embed S) a b))

theorem same_positive (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    positive ha = positive hb ↔ Associated a b :=
  class_eq.trans (unit_ratio_iff ha hb)

theorem fraction_class (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    cl S (fraction ha hb) = positive ha / positive hb :=
  map_div (cl S) (unitOf ha) (unitOf hb)

theorem fraction_compare (ha : a ∈ S⁰) (hb : b ∈ S⁰) (hc : c ∈ S⁰) (hd : d ∈ S⁰) :
    positive ha / positive hb = positive hc / positive hd ↔ Associated (a*d) (c*b) := by
  have cmp {T : Type} [CommGroup T] (a b c d : T) : a/b = c/d ↔ a*d = c*b :=
    div_eq_div_iff_mul_eq_mul
  exact (cmp (positive ha) (positive hb) (positive hc) (positive hd)).trans
    ((congrArg₂ Eq (positive_mul ha hd).symm (positive_mul hc hb).symm).to_iff.trans
      (same_positive _ _))

theorem reduced_compare [IsDomain S] [UniqueFactorizationMonoid S]
    (h : ReducedPair u a b) (k : ReducedPair v c d) (he : cl S u = cl S v) :
    Associated a c ∧ Associated b d := by
  have ht : positive h.left / positive h.right = positive k.left / positive k.right :=
    (fraction_class _ _).symm.trans ((congrArg (cl S) h.eq.symm).trans
      (he.trans ((congrArg (cl S) k.eq).trans (fraction_class _ _))))
  have hh := (fraction_compare h.left h.right k.left k.right).mp ht
  exact h.compare k hh

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

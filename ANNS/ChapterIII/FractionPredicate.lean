module

public import ANNS.ChapterIII.RegularFractions

/-! # ANNS III.2.64. The prelocal predicate of a single quotient on a given open set -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

abbrev Q (R : LocRingSpC) (x : R.space) := FractionRing (LocalRing R x)

def imageAt (R : LocRingSpC) {U : Opens R.space} (p : U) :
    Sections R.space U →+* Q R p.val :=
  (embed _).comp (germAt R p.property)

theorem image_cut (i : V ≤ U) (s : Sections R.space U) (p : V) :
    imageAt R p (cut i s) = imageAt R (U := U) ⟨_,i p.property⟩ s :=
  congrArg (embed _) (germ_cut i p.property s)

theorem regular_one (R : LocRingSpC) (U : Opens R.space) : Regular R (U := U) 1 := by
  intro p
  rw [map_one]
  exact one_mem _

theorem regular_mul {a b : Sections R.space U} (ha : Regular R a) (hb : Regular R b) :
    Regular R (a*b) := by
  intro p
  rw [map_mul]
  exact mul_mem (ha p) (hb p)

def quotients (R : LocRingSpC) : TopCat.PrelocalPredicate (X := R.space.toTopCat) (Q R) where
  pred {U} s := ∃ a b : Sections R.space U, Regular R b ∧
    ∀ p : U, s p * imageAt R p b = imageAt R p a
  res := by
    rintro U V i s ⟨a,b,hb,he⟩
    refine ⟨cut i.le a,cut i.le b,hb.cut_section i.le,fun p ↦ ?_⟩
    rw [image_cut,image_cut]
    exact he (i p)

theorem image_quotient (a : Sections R.space U) :
    (quotients R).pred (fun p : U ↦ imageAt R p a) :=
  ⟨a,1,regular_one _ _,fun p ↦ by rw [map_one,mul_one]⟩

theorem scaled_add {S : Type} [CommRing S] {a b c d u v : S}
    (h : u*b = a) (k : v*d = c) : (u+v)*(b*d) = a*d + c*b := by rw [← h,← k]; ring

theorem scaled_mul {S : Type} [CommRing S] {a b c d u v : S}
    (h : u*b = a) (k : v*d = c) : (u*v)*(b*d) = a*c := by rw [← h,← k]; ring

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

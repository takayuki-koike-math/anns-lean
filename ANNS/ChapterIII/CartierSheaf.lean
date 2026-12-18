module

public import ANNS.ChapterIII.CartierClasses

/-! # ANNS III.2.67. The sheaf of locally represented classes and Cartier divisors -/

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

abbrev Fiber (R : LocRingSpC) (x : R.space) := Class (LocalRing R x)
def classAt (R : LocRingSpC) {U : Opens R.space} (p : U) :
    (M R U)ˣ →* Fiber R p.val := (cl _).comp (atUnit R p)

def localClass (R : LocRingSpC) : TopCat.PrelocalPredicate (X := R.space.toTopCat) (Fiber R) where
  pred {U} d := ∃ f : (M R U)ˣ, ∀ p : U, classAt R p f = d p
  res := by
    rintro V U i d ⟨f,hf⟩
    exact ⟨resUnit i.le f,fun p ↦ hf (i p)⟩

def group (R : LocRingSpC) (U : Opens R.space) : Subgroup (∀ p : U, Fiber R p.val) where
  carrier := {d | (localClass R).sheafify.pred d}
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := localClass R)
    ⟨1,fun p ↦ map_one (classAt R p)⟩
  mul_mem' {s t} hs ht := (localClass R).sheafify_inductionOn₂' (localClass R) (localClass R)
    (· * ·) (by
      rintro V W u v ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨resUnit inf_le_left f * resUnit inf_le_right g,fun y ↦ ?_⟩
      rw [map_mul]
      exact congrArg₂ (· * ·) (hf ⟨_,y.property.1⟩) (hg ⟨_,y.property.2⟩)) hs ht
  inv_mem' {s} hs := (localClass R).sheafify_inductionOn' Inv.inv (by
    rintro V u ⟨f,hf⟩
    exact ⟨f⁻¹,fun p ↦ by rw [map_inv,hf]⟩) hs

abbrev Section (R : LocRingSpC) (U : Opens R.space) := ↥(group R U)
abbrev Divisor (R : LocRingSpC) := Section R ⊤

def restrict (i : V ≤ U) : Section R U →* Section R V where
  toFun s := ⟨fun p ↦ s.val ⟨_,i p.property⟩,(localClass R).sheafify.res (homOfLE i) _ s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def presheaf (R : LocRingSpC) : R.space.toTopCat.Presheaf CommGrpCat.{0} where
  obj U := CommGrpCat.of (Section R U.unop)
  map i := CommGrpCat.ofHom (restrict i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf (R : LocRingSpC) : R.space.toTopCat.Sheaf CommGrpCat.{0} :=
  ⟨presheaf R,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommGrpCat.{0}) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (localClass R).sheafify)⟩

def principal (R : LocRingSpC) (U : Opens R.space) : (M R U)ˣ →* Section R U where
  toFun f := ⟨fun p ↦ classAt R p f,TopCat.PrelocalPredicate.sheafifyOf (P := localClass R)
    ⟨f,fun _ ↦ rfl⟩⟩
  map_one' := Subtype.ext (funext fun p ↦ map_one (classAt R p))
  map_mul' f g := Subtype.ext (funext fun p ↦ map_mul (classAt R p) f g)

theorem principal_res (i : V ≤ U) (f : (M R U)ˣ) :
    restrict i (principal R U f) = principal R V (resUnit i f) := rfl

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

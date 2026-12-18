module

public import ANNS.ChapterIII.FractionPredicate

/-! # ANNS III.2.64. Sheafification of local quotients as a sheaf of commutative rings -/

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

def ring (R : LocRingSpC) (U : Opens R.space) : Subring (∀ p : U, Q R p.val) where
  carrier := {s | (quotients R).sheafify.pred s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := quotients R)
    ⟨0,1,regular_one _ _,fun p ↦ by rw [map_zero];exact zero_mul _⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := quotients R)
    ⟨1,1,regular_one _ _,fun p ↦ one_mul _⟩
  add_mem' {s t} hs ht := (quotients R).sheafify_inductionOn₂' (quotients R) (quotients R)
    (· + ·) (by
      rintro V W u v ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
      refine ⟨cut inf_le_left a * cut inf_le_right d + cut inf_le_right c * cut inf_le_left b,
        cut inf_le_left b * cut inf_le_right d,
        regular_mul (hb.cut_section _) (hd.cut_section _),fun p ↦ ?_⟩
      simp only [map_mul,map_add,image_cut]
      exact scaled_add (he ⟨_,p.property.1⟩) (hf ⟨_,p.property.2⟩)) hs ht
  neg_mem' {s} hs := (quotients R).sheafify_inductionOn' Neg.neg (by
    rintro V u ⟨a,b,hb,he⟩
    refine ⟨-a,b,hb,fun p ↦ ?_⟩
    rw [neg_mul,he,map_neg]) hs
  mul_mem' {s t} hs ht := (quotients R).sheafify_inductionOn₂' (quotients R) (quotients R)
    (· * ·) (by
      rintro V W u v ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
      refine ⟨cut inf_le_left a * cut inf_le_right c,cut inf_le_left b * cut inf_le_right d,
        regular_mul (hb.cut_section _) (hd.cut_section _),fun p ↦ ?_⟩
      simp only [map_mul,image_cut]
      exact scaled_mul (he ⟨_,p.property.1⟩) (hf ⟨_,p.property.2⟩)) hs ht

abbrev M (R : LocRingSpC) (U : Opens R.space) := ↥(ring R U)

def res (i : V ≤ U) : M R U →+* M R V where
  toFun f := ⟨fun p ↦ f.val ⟨_,i p.property⟩,(quotients R).sheafify.res (homOfLE i) f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (R : LocRingSpC) : R.space.toTopCat.Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (M R U.unop)
  map i := CommRingCat.ofHom (res i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf (R : LocRingSpC) : R.space.toTopCat.Sheaf CommRingCat.{0} :=
  ⟨presheaf R,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{0}) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (quotients R).sheafify)⟩

theorem local_rep (f : M R U) (p : U) :
    ∃ (V : Opens R.space) (_ : p.val ∈ V) (i : V ≤ U) (a b : Sections R.space V),
      Regular R b ∧ ∀ y : V, f.val ⟨_,i y.property⟩ * imageAt R y b = imageAt R y a := by
  obtain ⟨V,hp,i,he⟩ := f.property p
  exact ⟨V,hp,i.le,he⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

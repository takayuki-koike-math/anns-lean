module

public import ANNS.ChapterIII.MeromorphicSheaf

/-! # ANNS III.2.64. The structure sheaf embeds into meromorphic functions, including infinitesimals -/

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

def atPoint (R : LocRingSpC) {U : Opens R.space} (p : U) : M R U →+* Q R p.val where
  toFun s := s.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ext {f g : M R U} (he : ∀ p : U, atPoint R p f = atPoint R p g) :
    f = g := Subtype.ext (funext he)

def incl (R : LocRingSpC) (U : Opens R.space) : Sections R.space U →+* M R U where
  toFun a := ⟨fun p ↦ imageAt R p a,TopCat.PrelocalPredicate.sheafifyOf (image_quotient a)⟩
  map_zero' := ext fun p ↦ map_zero (imageAt R p)
  map_one' := ext fun p ↦ map_one (imageAt R p)
  map_add' a b := ext fun p ↦ map_add (imageAt R p) a b
  map_mul' a b := ext fun p ↦ map_mul (imageAt R p) a b

theorem atPoint_incl (p : U) (s : Sections R.space U) :
    atPoint R p (incl R U s) = imageAt R p s := rfl

theorem atPoint_res (i : V ≤ U) (f : M R U) (p : V) :
    atPoint R p (res i f) = atPoint R (U := U) ⟨_,i p.property⟩ f := rfl

theorem incl_cut (i : V ≤ U) (s : Sections R.space U) :
    res i (incl R U s) = incl R V (cut i s) :=
  ext fun p ↦ (image_cut i s p).symm

def inclusion (R : LocRingSpC) : R.space.sheaf ⟶ sheaf R where
  hom :=
    { app := fun U ↦ CommRingCat.ofHom (incl R U.unop)
      naturality := fun _ _ i ↦ CommRingCat.hom_ext (RingHom.ext fun s ↦ (incl_cut i.unop.le s).symm) }

theorem incl_injective (R : LocRingSpC) (U : Opens R.space) :
    Function.Injective (incl R U) := by
  intro s t he
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro x hx
  exact injective _ (congrArg (atPoint R (U := U) ⟨x,hx⟩) he)

theorem nilpotent_iff (a : Sections R.space U) :
    IsNilpotent (incl R U a) ↔ IsNilpotent a := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,incl_injective R U (by rw [map_pow,hn,map_zero])⟩
  exact fun h ↦ h.map _

def Holomorphic (f : M R U) : Prop := f ∈ range (incl R U)

theorem holomorphic_quotient (f : M R U) {a b : Sections R.space U} (hb : Regular R b)
    (he : ∀ y : U, f.val y * imageAt R y b = imageAt R y a)
    (hf : ∀ y : U, f.val y ∈ range (embed _)) : Holomorphic f := by
  obtain ⟨c,hc,_⟩ := hb.quotient (g := a) fun y ↦ (hol_iff (hb y) (he y)).mp (hf y)
  refine ⟨c,ext fun p ↦ ?_⟩
  have hu : IsUnit (imageAt R p b) := invertible_iff.mpr (hb p)
  apply hu.mul_left_inj.mp
  rw [atPoint_incl,← map_mul,mul_comm c,← hc]
  exact (he p).symm

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

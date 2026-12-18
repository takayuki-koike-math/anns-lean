module

public import ANNS.ChapterIII.QuotientGermFields

/-! # ANNS III.2.28. The sheaf of rings on the closed subspace -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

def ring (D : Opens J.base) : Subring (∀ x : D, J.Q x.val) where
  carrier := {f | J.represents.sheafify.pred f}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := J.represents)
    ⟨⊤,fun _ _ ↦ trivial,0,fun _ ↦ map_zero _⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := J.represents)
    ⟨⊤,fun _ _ ↦ trivial,1,fun _ ↦ map_one _⟩
  add_mem' {a b} ha hb := J.represents.sheafify_inductionOn₂' J.represents J.represents
    (· + ·) (by
      rintro D E u v ⟨U,i,s,hs⟩ ⟨V,j,t,ht⟩
      refine ⟨U ⊓ V,fun y hy ↦ ⟨i hy.1,j hy.2⟩,
        R.space.presheaf.map (homOfLE inf_le_left).op s +
        R.space.presheaf.map (homOfLE inf_le_right).op t,fun x ↦ ?_⟩
      rw [map_add,J.proj_res,J.proj_res]
      exact congrArg₂ (· + ·) (hs ⟨x.val,x.property.1⟩) (ht ⟨x.val,x.property.2⟩)) ha hb
  mul_mem' {a b} ha hb := J.represents.sheafify_inductionOn₂' J.represents J.represents
    (· * ·) (by
      rintro D E u v ⟨U,i,s,hs⟩ ⟨V,j,t,ht⟩
      refine ⟨U ⊓ V,fun y hy ↦ ⟨i hy.1,j hy.2⟩,
        R.space.presheaf.map (homOfLE inf_le_left).op s *
        R.space.presheaf.map (homOfLE inf_le_right).op t,fun x ↦ ?_⟩
      rw [map_mul,J.proj_res,J.proj_res]
      exact congrArg₂ (· * ·) (hs ⟨x.val,x.property.1⟩) (ht ⟨x.val,x.property.2⟩)) ha hb
  neg_mem' {a} ha := J.represents.sheafify_inductionOn' Neg.neg (by
    rintro D u ⟨U,i,s,hs⟩
    refine ⟨U,i,-s,fun x ↦ ?_⟩
    rw [map_neg,hs]) ha

def restrict {D E : Opens J.base} (i : D ⟶ E) : J.ring E →+* J.ring D where
  toFun f := ⟨fun x ↦ f.val ⟨x.val,i.le x.property⟩,J.represents.sheafify.res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : J.base.Presheaf CommRingCat.{0} where
  obj D := CommRingCat.of (J.ring D.unop)
  map i := CommRingCat.ofHom (J.restrict i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : J.base.Sheaf CommRingCat.{0} :=
  ⟨J.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{0}) J.presheaf).mpr
    (TopCat.subpresheafToTypes.isSheaf J.represents.sheafify)⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry

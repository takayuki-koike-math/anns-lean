module

public import ANNS.ChapterIII.IdealSupport

/-! # ANNS III.2.28. Locally representable families of classes of germs on the support -/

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

abbrev base := TopCat.of J.support

abbrev j : J.base ⟶ R.space.toTopCat := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev pre (V : Opens R.space) : Opens J.base := (Opens.map J.j).obj V

abbrev Q (x : J.base) := LocalRing R x.val ⧸ J.atPoint x.val

theorem quot_nontrivial (x : J.base) : Nontrivial (J.Q x) :=
  Ideal.Quotient.nontrivial_iff.mpr x.property

def proj (x : J.base) (h : x.val ∈ U) : Sections R.space U →+* J.Q x :=
  (Ideal.Quotient.mk _).comp (R.space.presheaf.germ U x.val h).hom

theorem proj_res (i : V ⟶ U) (x : J.base) (h : x.val ∈ V) (s : Sections R.space U) :
    J.proj x h (R.space.presheaf.map i.op s) = J.proj x (i.le h) s :=
  congrArg (Ideal.Quotient.mk _) (R.space.presheaf.germ_res_apply i x.val h s)

theorem proj_eq_zero (x : J.base) (h : x.val ∈ U) (s : Sections R.space U) :
    J.proj x h s = 0 ↔ R.space.presheaf.germ U x.val h s ∈ J.atPoint x.val :=
  Ideal.Quotient.eq_zero_iff_mem

def represents : TopCat.PrelocalPredicate (X := J.base) J.Q where
  pred {D} f := ∃ (V : Opens R.space) (i : D ≤ J.pre V) (s : Sections R.space V),
    ∀ x : D, J.proj x.val (i x.property) s = f x
  res := by
    rintro D E i f ⟨V,h,s,e⟩
    exact ⟨V,i.le.trans h,s,fun x ↦ e ⟨x.val,i.le x.property⟩⟩

theorem local_class (D : Opens J.base) (i : D ≤ J.pre V) (s : Sections R.space V) :
    J.represents.sheafify.pred (fun x : D ↦ J.proj x.val (i x.property) s) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨V,i,s,fun _ ↦ rfl⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry

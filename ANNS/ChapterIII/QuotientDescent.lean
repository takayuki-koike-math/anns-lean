module

public import ANNS.ChapterIII.QuotientSections

/-! # ANNS III.2.28. Maps out of a sheaf quotient from the sectionwise kernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.RingQuotient

open AlgebraicGeometry ANNS.ChapterII.Ringed TopCat.Presheaf Filter
open scoped Topology Classical

variable {X Y : TopCat.{0}} {F G : X.Presheaf CommRingCat.{0}} (φ : F ⟶ G)

variable {B C : X.Sheaf CommRingCat.{0}} {f : F ⟶ B.obj} {g : F ⟶ C.obj}

def Kills (f : F ⟶ B.obj) (g : F ⟶ C.obj) : Prop :=
  ∀ (U : Opens X) (s : F.obj (op U)), f.app (op U) s = 0 → g.app (op U) s = 0

def liftTo (h : Kills f g) : presheaf f ⟶ C.obj where
  app D := CommRingCat.ofHom (Ideal.Quotient.lift (ker f D) (g.app D).hom (h D.unop))
  naturality U V i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := ker f U) s
    exact ConcreteCategory.congr_hom (g.naturality i) a

def fromQuotient (h : Kills f g) : sheaf f ⟶ C :=
  ObjectProperty.homMk (sheafifyLift _ (liftTo h) C.property)

theorem fromQuotient_mk (h : Kills f g) : mk f ≫ (fromQuotient h).hom = g := by
  change (project f ≫ toSheafify _ _) ≫ sheafifyLift _ _ _ = _
  rw [Category.assoc,toSheafify_sheafifyLift]
  ext
  rfl

def induced (hf : HasLocalLifts f) (h : Kills f g) : B ⟶ C :=
  (comparison f hf).inv ≫ fromQuotient h

theorem induced_comp (hf : HasLocalLifts f) (h : Kills f g) :
    f ≫ (induced hf h).hom = g := by
  calc
    _ = (mk f ≫ (comparison f hf).hom.hom) ≫ (induced hf h).hom :=
      congrArg (· ≫ (induced hf h).hom) (descend_mk f).symm
    _ = mk f ≫ (fromQuotient h).hom := by
      rw [Category.assoc,← ObjectProperty.FullSubcategory.comp_hom]
      simp only [induced,Iso.hom_inv_id_assoc]
    _ = _ := fromQuotient_mk h

end ANNS.ChapterIII.ComplexGeometry.RingQuotient

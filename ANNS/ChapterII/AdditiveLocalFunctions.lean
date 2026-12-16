module

public import Mathlib.Topology.Sheaves.LocalPredicate
public import ANNS.ChapterII.ConstantPresheaf

/-! # ANNS II.3.60. Sheaves of abelian groups cut out by a local condition -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

structure AddLocal (X : TopCat.{u}) (A : Type u) [AddCommGroup A]
    extends TopCat.LocalPredicate (fun _ : X ↦ A) where
  zero_mem : ∀ U : Opens X, pred (0 : U → A)
  add_mem : ∀ {U : Opens X} {f g : U → A}, pred f → pred g → pred (f + g)
  neg_mem : ∀ {U : Opens X} {f : U → A}, pred f → pred (-f)

namespace AddLocal
variable {X : TopCat.{u}} {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (P : AddLocal X A) (Q : AddLocal X B)

def group (U : Opens X) : AddSubgroup (U → A) where
  carrier := {f | P.pred f}
  zero_mem' := P.zero_mem U
  add_mem' := P.add_mem
  neg_mem' := P.neg_mem

def resHom {U V : Opens X} (i : V ⟶ U) : P.group U →+ P.group V where
  toFun f := ⟨f.val ∘ i, P.res i f.val f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def presheaf : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (P.group U.unop)
  map i := AddCommGrpCat.ofHom (P.resHom i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : X.Sheaf AddCommGrpCat.{u} :=
  ⟨P.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf P.toLocalPredicate)⟩

variable (e : A →+ B) (he : ∀ {U : Opens X} {f : U → A}, P.pred f → Q.pred (e ∘ f))

include he in
def applyHom (U : Opens X) : P.group U →+ Q.group U where
  toFun f := ⟨e ∘ f.val,he f.property⟩
  map_zero' := Subtype.ext (funext (fun _ ↦ e.map_zero))
  map_add' _ _ := Subtype.ext (funext (fun _ ↦ e.map_add _ _))

include he in
def map : P.sheaf ⟶ Q.sheaf where
  hom := { app := fun U ↦ AddCommGrpCat.ofHom (P.applyHom Q e he U.unop)
           naturality := fun _ _ _ ↦ rfl }

end AddLocal

end ANNS.ChapterII

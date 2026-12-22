module

public import ANNS.ChapterII.CechFirstGlobal
public import ANNS.ChapterII.AdditiveLocalFunctions
public import ANNS.ChapterII.CechRefinementInjective

/-! # ANNS IV.6.8. Abelian sheaves with additive conditions on pointwise representatives. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

/-- The varying-fiber form of II.3.60 (AddLocal).
Values are germs or jets at the individual points. -/
structure Coeff (E : Y → Type) [∀ p, AddCommGroup (E p)]
    extends TopCat.LocalPredicate (X := TopCat.of Y) E where
  zero_mem : ∀ U : Opens Y, pred (0 : (q : U) → E q.val)
  add_mem : ∀ {U : Opens Y} {f g : (q : U) → E q.val}, pred f → pred g → pred (f + g)
  neg_mem : ∀ {U : Opens Y} {f : (q : U) → E q.val}, pred f → pred (-f)

namespace Coeff
variable (P : Coeff E) (Q : Coeff B)

def group (U : Opens Y) : AddSubgroup ((q : U) → E q.val) where
  carrier := {f | P.pred f}
  zero_mem' := P.zero_mem U
  add_mem' := P.add_mem
  neg_mem' := P.neg_mem

def resHom {U V : Opens Y} (i : V ⟶ U) : P.group U →+ P.group V where
  toFun f := ⟨fun p => f.val ⟨p.val,leOfHom i p.property⟩,P.res i f.val f.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def presheaf : (TopCat.of Y).Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (P.group U.unop)
  map i := AddCommGrpCat.ofHom (P.resHom i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : AbSheaf (TopCat.of Y) :=
  ⟨P.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf P.toLocalPredicate)⟩

variable (e : ∀ p, E p →+ B p)
    (he : ∀ {U : Opens Y} {f : (q : U) → E q.val}, P.pred f →
      Q.pred (fun q => e q.val (f q)))

include he in
def applyHom (U : Opens Y) : P.group U →+ Q.group U where
  toFun f := ⟨fun q => e q.val (f.val q),he f.property⟩
  map_zero' := Subtype.ext (funext (fun q => (e q.val).map_zero))
  map_add' _ _ := Subtype.ext (funext (fun q => (e q.val).map_add _ _))

include he in
def map : P.sheaf ⟶ Q.sheaf where
  hom := { app := fun U => AddCommGrpCat.ofHom (P.applyHom Q e he U.unop)
           naturality := fun _ _ _ => rfl }

abbrev HOne := Hs P.sheaf 1

end Coeff

end
end ANNS.ChapterIV.GermCohomology

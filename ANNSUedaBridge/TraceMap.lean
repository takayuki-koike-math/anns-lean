module

public import ANNSUedaBridge.TraceEvaluate

/-! # ANNS IV.6.9. The canonical comparison on sections and its injectivity. -/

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

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

namespace Realization
variable (D : Realization F P) {U V : Opens X} {W : Opens (TopCat.of Z)}

theorem decode_regular (a : S (Trace.inv Z F).obj W) : P.pred (U := W) (D.decode a) := by
  apply P.locality
  intro p
  obtain ⟨U,hp,h,b,hb⟩ := local_lift a p.val p.property
  refine ⟨tr Z U,hp,homOfLE h,?_⟩
  have he : (fun q : tr Z U => D.decode a ⟨q.val,h q.property⟩) = (D.trace U b).val := by
    funext q
    rw [← D.decode_res h,← hb,D.decode_onSec]
  exact he.symm ▸ (D.trace U b).property

def onOpen (W : Opens (TopCat.of Z)) : S (Trace.inv Z F).obj W →+ P.group W where
  toFun a := ⟨D.decode a,D.decode_regular a⟩
  map_zero' := Subtype.ext (funext fun p =>
    ((D.decodeAt p.val).comp (germ (Trace.inv Z F).obj W p.val p.property).hom).map_zero)
  map_add' a b := Subtype.ext (funext fun p =>
    ((D.decodeAt p.val).comp (germ (Trace.inv Z F).obj W p.val p.property).hom).map_add a b)

def comparison : Trace.inv Z F ⟶ P.sheaf where
  hom := {
    app T := AddCommGrpCat.ofHom (D.onOpen T.unop)
    naturality := by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro s
      exact Subtype.ext (funext (D.decode_res i.unop.le s)) }

theorem comparison_onSec (a : S F.obj U) :
    D.comparison.hom.app (op (tr Z U)) (onSec Z F U a) = D.trace U a :=
  Subtype.ext (funext (D.decode_onSec a))

theorem section_injective (W : Opens (TopCat.of Z)) : Injective (D.onOpen W) := by
  intro s t e
  apply section_ext (Trace.inv Z F) W
  intro z hz
  exact D.decodeAt_injective z (congrArg (fun a => a.val ⟨z,hz⟩) e)

end Realization

end
end ANNS.ChapterIV.GermCohomology

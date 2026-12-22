module

public import ANNSUedaBridge.TraceLift

/-! # ANNS IV.6.9. A local criterion for a pointwise realization. -/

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
variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : X → Type} [∀ p, AddCommGroup (E p)]
    (P : Coeff E) (Q : Coeff (fun p : Z => E p.val))

namespace Realization

/-- A family on the ambient space is determined locally by its value at the point. -/
def Separated : Prop :=
  ∀ {U V : Opens X} (a : P.group U) (b : P.group V) (x : X) (hx : x ∈ U) (hy : x ∈ V),
    a.val ⟨x,hx⟩ = b.val ⟨x,hy⟩ →
      ∀ᶠ y in nhds x, ∀ (ha : y ∈ U) (hb : y ∈ V), a.val ⟨y,ha⟩ = b.val ⟨y,hb⟩

theorem same_of_separated (h : Separated P) {U V : Opens X} (a : P.group U)
    (b : P.group V) (x : X) (hx : x ∈ U) (hy : x ∈ V) (e : a.val ⟨x,hx⟩ = b.val ⟨x,hy⟩) :
    germ P.presheaf U x hx a = germ P.presheaf V x hy b := by
  obtain ⟨W,hw,ho,hx'⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((U.isOpen.inter V.isOpen).mem_nhds
      (show x ∈ (U : Set X) ∩ V from ⟨hx,hy⟩)) (h a b x hx hy e))
  let T : Opens X := ⟨W,ho⟩
  have i : T ≤ U := fun _ ht => (hw ht).1.1
  have j : T ≤ V := fun _ ht => (hw ht).1.2
  have he : P.resHom (homOfLE i) a = P.resHom (homOfLE j) b :=
    Subtype.ext (funext (fun p => (hw p.property).2 _ _))
  exact (germ_res_apply P.presheaf (homOfLE i) x hx' a).symm.trans
    ((congrArg (fun t : P.group T => germ P.presheaf T x hx' t) he).trans
      (germ_res_apply P.presheaf (homOfLE j) x hx' b))

abbrev cut (Z : Set X) (U : Opens X) := tr (X := TopCat.of X) Z U

def ofLocal (hs : Separated P)
    (hr : ∀ {U : Opens X} (a : P.group U), Q.pred (U := cut Z U)
      (fun p => a.val ⟨p.val.val,p.property⟩))
    (hl : ∀ {W : Opens Z} (a : Q.group W) (p : W),
      ∃ (U : Opens X) (_ : p.val.val ∈ U) (h : cut Z U ≤ W) (b : P.group U),
        ∀ q : cut Z U, b.val ⟨q.val.val,q.property⟩ = a.val ⟨q.val,h q.property⟩) :
    Realization (X := TopCat.of X) (Z := Z) P.sheaf Q where
  trace U := {
    toFun := fun a : P.group U => ⟨_,hr a⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  res_val _ _ _ _ := rfl
  same a b p hp hq := same_of_separated P hs a b p.val hp hq
  near := hl

end Realization

end
end ANNS.ChapterIV.GermCohomology

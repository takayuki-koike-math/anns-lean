module

public import ANNS.ChapterII.UniversalMorphisms
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.IsLimit

/-! # ANNS II.3.22–23. Diagonal functors and universal arrows -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w

variable {I : Type w} [SmallCategory I] {C : Type u} [Category.{v} C]

theorem remark_3_22 [LocallySmall.{w} C] : LocallySmall.{w} (I ⥤ C) := inferInstance

/-- The injection into the product of the Hom sets in II.3.22. -/
def remark_3_22_components (F G : I ⥤ C) :
    (F ⟶ G) ↪ ∀ i, F.obj i ⟶ G.obj i where
  toFun α := α.app
  inj' := fun _ _ h ↦ NatTrans.ext (funext fun i ↦ congrFun h i)

variable {F : I ⥤ C}

theorem definition_3_23_limit (t : Cone F) :
    Nonempty (IsLimit t) ↔ UniversalTo (Functor.const I) F t.pt t.π := by
  constructor
  · rintro ⟨h⟩ X f
    let s : Cone F := ⟨X,f⟩
    exact ⟨h.lift s, NatTrans.ext (funext (h.fac s)),
      fun m hm ↦ h.uniq s m (fun i ↦ NatTrans.congr_app hm i)⟩
  · intro h
    refine ⟨IsLimit.ofExistsUnique (fun s ↦ ?_)⟩
    obtain ⟨m,hm,hu⟩ := h s.pt s.π
    exact ⟨m, fun i ↦ NatTrans.congr_app hm i,
      fun n hn ↦ hu n (NatTrans.ext (funext hn))⟩

theorem definition_3_23_colimit (t : Cocone F) :
    Nonempty (IsColimit t) ↔ UniversalFrom (Functor.const I) F t.pt t.ι := by
  constructor
  · rintro ⟨h⟩ X f
    let s : Cocone F := ⟨X,f⟩
    exact ⟨h.desc s, NatTrans.ext (funext (h.fac s)),
      fun m hm ↦ h.uniq s m (fun i ↦ NatTrans.congr_app hm i)⟩
  · intro h
    refine ⟨IsColimit.ofExistsUnique (fun s ↦ ?_)⟩
    obtain ⟨m,hm,hu⟩ := h s.pt s.ι
    exact ⟨m, fun i ↦ NatTrans.congr_app hm i,
      fun n hn ↦ hu n (NatTrans.ext (funext hn))⟩

end ANNS.ChapterII

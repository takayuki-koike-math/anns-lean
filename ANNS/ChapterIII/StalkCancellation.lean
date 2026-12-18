module

public import ANNS.ChapterIII.ClosedSubspace

/-! # ANNS III.2.28. Morphisms into a quotient are determined by their ambient composition -/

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

namespace ClosedEmbedding

variable {S L : LocRingSpC} {i : S ⟶ R} {f g : T ⟶ S}

theorem ext {X Y : LocallyRingedSpace.{0}} (a b : X ⟶ Y) (e : a.base = b.base)
    (h : ∀ x, HEq (a.stalkMap x) (b.stalkMap x)) : a = b := by
  apply LocallyRingedSpace.Hom.ext'
  rcases a with ⟨⟨a,u⟩,ha⟩
  rcases b with ⟨⟨b,v⟩,hb⟩
  change a = b at e
  subst b
  have he : u = v := by
    apply NatTrans.ext
    funext D
    apply ConcreteCategory.hom_ext
    intro s
    apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map a).obj D.unop)
    intro x hx
    let α : X.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨a,u⟩
    let β : X.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨a,v⟩
    have e : α.stalkMap x = β.stalkMap x := eq_of_heq (h x)
    exact (PresheafedSpace.stalkMap_germ_apply α D.unop x hx s).symm.trans
      ((ConcreteCategory.congr_hom e _).trans
        (PresheafedSpace.stalkMap_germ_apply β D.unop x hx s))
  subst v
  rfl

theorem mono (hi : Function.Injective i.val.base)
    (hs : ∀ y, Function.Surjective (i.val.stalkMap y)) : Mono i := by
  constructor
  intro Z a b e
  have hb : a.val.base = b.val.base := by
    ext z
    exact hi (congrArg (fun f : Z ⟶ R ↦ f.val.base z) e)
  apply Subtype.ext
  apply ext _ _ hb
  intro z
  have he : HEq ((a ≫ i).val.stalkMap z) ((b ≫ i).val.stalkMap z) := by rw [e]
  rw [LocRingSpC.comp_stalk,LocRingSpC.comp_stalk] at he
  suffices lemma' : ∀ {x y : S.space} (_ : x = y) (u : S.space.presheaf.stalk x ⟶
      Z.space.presheaf.stalk z) (v : S.space.presheaf.stalk y ⟶ Z.space.presheaf.stalk z),
      HEq (i.val.stalkMap x ≫ u) (i.val.stalkMap y ≫ v) → HEq u v from
    lemma' (congrArg (fun p ↦ p z) hb) _ _ he
  rintro x _ rfl u v huv
  apply heq_of_eq
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨r,rfl⟩ := hs x t
  exact ConcreteCategory.congr_hom (eq_of_heq huv) r

end ClosedEmbedding

end ANNS.ChapterIII.ComplexGeometry

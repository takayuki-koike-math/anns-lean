module

public import ANNS.ChapterII.SupportPullSupport
public import ANNS.ChapterII.DerivedAcrossUnique
public import ANNS.ChapterII.DerivedAcrossCanonical

/-! # ANNS II.3.69–73, II.3.79. Actual transformations on sections of abelian sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u

open OrderedCech OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext enough BaseMap.additive BaseMap.left BaseMap.right
variable {X Y Z : TopCat.{u}} {Φ Φ' : Supports X} {Ψ Ψ' : Supports Y} {Ω : Supports Z}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}
    (f : Y ⟶ X)


variable (h : Pulls f Φ Ψ)

include h in
def supportedSection (a : F ⟶ (push f).obj G)
    (s : (Γ Φ).obj F) : (Γ Ψ).obj G := by
  let t := sec f a ⊤ (includeSections Φ F s)
  have he : support G t ∈ Ψ.sets :=
    Ψ.smaller (h ((range_iff Φ F _).mp ⟨s,rfl⟩)) (support_pull f a _) (closed G t)
  rw [← support_eq] at he
  exact (⟨t,he⟩ : supported (AbelianSupports.Z Y) Ψ ((ConstantRing.restore Y).obj G))

def onSections (a : F ⟶ (push f).obj G) : (Γ Φ).obj F ⟶ (Γ Ψ).obj G :=
  AddCommGrpCat.ofHom {
    toFun := supportedSection f h a
    map_zero' := injective Ψ G (by
      change sec f a ⊤ (includeSections Φ F 0) = includeSections Ψ G 0
      rw [map_zero,map_zero,map_zero])
    map_add' := fun s t ↦ injective Ψ G (by
      change sec f a ⊤ (includeSections Φ F (s+t)) = includeSections Ψ G (_+_)
      rw [map_add,map_add,map_add]
      rfl) }

theorem onSections_apply (a : F ⟶ (push f).obj G) (s : (Γ Φ).obj F) :
    includeSections Ψ G (onSections f h a s) = sec f a ⊤ (includeSections Φ F s) := rfl

theorem onSections_square (a : F ⟶ (push f).obj G) (b : F' ⟶ (push f).obj G')
    (k : F ⟶ F') (l : G ⟶ G') (e : k ≫ b = a ≫ (push f).map l) :
    (Γ Φ).map k ≫ onSections f h b = onSections f h a ≫ (Γ Ψ).map l := by
  ext s
  exact injective Ψ G' (sec_square f a b k l e ⊤ (includeSections Φ F s))

include h in
def supportedUnit : Γ Φ ⟶ inv f ⋙ Γ Ψ where
  app F := onSections f h (BaseMap.unit f F)
  naturality _ _ k := onSections_square f h _ _ _ _ ((adj f).unit.naturality k)

def ordinaryUnit : evaluate (⊤ : Opens X) ⟶ inv f ⋙ evaluate ⊤ where
  app F := (BaseMap.unit f F).hom.app (op ⊤)
  naturality F F' k := by
    ext s
    exact sec_square f _ _ k ((inv f).map k) ((adj f).unit.naturality k) ⊤ s

end ANNS.ChapterII.SheafModules.AbelianSupports

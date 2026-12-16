import ANNS.ChapterII.SupportPullLaws
import ANNS.ChapterII.SupportPullExt

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open SheafModules SheafModules.AbelianSupports
open OrderedCech OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough lemma_3_69

universe u

variable {X Y Z : TopCat.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {Φ : Supports X} {Ψ : Supports Y} {Ω : Supports Z}
    {F : AbSheaf X} {G : AbSheaf Y} {B : AbSheaf Z}
    (a : F ⟶ (push f).obj G) (b : G ⟶ (push g).obj B)

example (D : Set X) (q : ℕ) :
    (H (Supports.inSet D) q).obj F ⟶ (H (Supports.inSet (f ⁻¹' D)) q).obj G :=
  supportedPull f (pulls_inSet f D) a q

example (hf : Pulls f Φ Ψ) (hg : Pulls g Ψ Ω) (q : ℕ) :
    supportedPull (g ≫ f) (pulls_comp f g hf hg) (compose f a g b) q =
      supportedPull f hf a q ≫ supportedPull g hg b q :=
  supportedPull_comp f hf a g hg b q

example [T2Space X] [T2Space Y] (h : IsProperMap f) (q : ℕ) (x : (H (Supports.compact X) q).obj F) :
    (discardExt (Supports.compact Y) q).app G (supportedPull f (pulls_compact f h) a q x) =
      pullSheaf f a q ((discardExt (Supports.compact X) q).app F x) :=
  pull_discard f a (pulls_compact f h) q x

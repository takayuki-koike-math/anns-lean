module

public import ANNS.ChapterII.SupportPullForget
public import ANNS.ChapterII.CechBaseComparison

/-! # ANNS II.3.69–73, II.3.79. The ordinary part agrees with pullback on Ext and the Čech colimit. -/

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
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive lemma_3_69 enough BaseMap.additive BaseMap.left BaseMap.right
variable {X Y Z : TopCat.{u}} {Φ Φ' : Supports X} {Ψ Ψ' : Supports Y} {Ω : Supports Z}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}
    (f : Y ⟶ X)


variable (a : F ⟶ (push f).obj G)

theorem pull_ext (q : ℕ) (x : (ordinary ⊤ q).obj F) :
    (toExt Y q).hom.app G (ordinaryPull f a q x) =
      pullSheaf f a q ((toExt X q).hom.app F x) := by
  induction q generalizing F G with
  | zero =>
    have e := ConcreteCategory.congr_hom (ordinaryPull_zero f a) x
    rw [ext_zero,ext_zero]
    exact (congrArg (atTop G).symm e).trans (pullSheaf_section f a _).symm
  | succ q ih =>
    obtain ⟨y,rfl⟩ := ordinary_surjective_boundary (row F) (seq F) q x
    obtain ⟨b,c,hb,hc⟩ := row_extension f (R := row G) (seq F) a
    have k := ConcreteCategory.congr_hom
      (ordinaryPull_boundary f (seq F) (seq G) a b c hb hc q) y
    simp only [ConcreteCategory.comp_apply] at k
    refine (congrArg ((toExt Y (q+1)).hom.app G) k).trans ?_
    refine (ext_boundary (seq G) q _).trans ?_
    refine (congrArg (connectingS (seq G) q) (ih c y)).trans ?_
    refine (pullSheaf_delta f (seq F) (seq G) a b c hb hc _).symm.trans ?_
    exact congrArg (pullSheaf f a (q+1)) (ext_boundary (seq F) q y).symm

theorem pull_cech (q : ℕ) (x : (ordinary ⊤ q).obj F) (z : Global F q)
    (hz : (toExt X q).hom.app F x = globalMap F q z) :
    (toExt Y q).hom.app G (ordinaryPull f a q x) =
      globalMap G q (pullGlobal f a q z) := by
  rw [pull_ext,hz,pullSheaf_global]

theorem pull_discard (h : Pulls f Φ Ψ) (q : ℕ) (x : (H Φ q).obj F) :
    (discardExt Ψ q).app G (supportedPull f h a q x) =
      pullSheaf f a q ((discardExt Φ q).app F x) := by
  have k := ConcreteCategory.congr_hom (pull_forget f h a q) x
  exact (congrArg ((toExt Y q).hom.app G) k.symm).trans (pull_ext f a q _)

end ANNS.ChapterII.SheafModules.AbelianSupports

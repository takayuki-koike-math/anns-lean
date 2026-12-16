module

public import ANNS.ChapterII.SupportPullSections
public import ANNS.ChapterII.DerivedAcrossMap

/-! # ANNS II.3.69–73, II.3.79. Pullback on ordinary cohomology and its compatibility with the connecting map. -/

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

def ordinaryPull (q : ℕ) : (ordinary (⊤ : Opens X) q).obj F ⟶ (ordinary (⊤ : Opens Y) q).obj G :=
  DerivedAcross.map (inv f) (ordinaryUnit f) (adjoint f a) q

theorem ordinaryPull_section :
    (ordinaryUnit f).app F ≫ (evaluate (⊤ : Opens Y)).map (adjoint f a) = a.hom.app (op ⊤) := by
  ext s
  exact (sec_unit f a ⊤ s).symm

theorem ordinaryPull_zero :
    ordinaryPull f a 0 ≫ (evaluate (⊤ : Opens Y)).rightDerivedZeroIsoSelf.hom.app G =
      (evaluate (⊤ : Opens X)).rightDerivedZeroIsoSelf.hom.app F ≫ a.hom.app (op ⊤) := by
  rw [ordinaryPull,DerivedAcross.map_zero,ordinaryPull_section]

theorem ordinaryPull_base :
    (evaluate (⊤ : Opens X)).toRightDerivedZero.app F ≫ ordinaryPull f a 0 =
      a.hom.app (op ⊤) ≫ (evaluate (⊤ : Opens Y)).toRightDerivedZero.app G := by
  rw [ordinaryPull,DerivedAcross.map_base,← Category.assoc,ordinaryPull_section]

theorem ordinaryPull_square (b : F' ⟶ (push f).obj G')
    (k : F ⟶ F') (l : G ⟶ G') (e : k ≫ b = a ≫ (push f).map l) (q : ℕ) :
    (ordinary (⊤ : Opens X) q).map k ≫ ordinaryPull f b q = ordinaryPull f a q ≫ (ordinary (⊤ : Opens Y) q).map l :=
  DerivedAcross.map_natural (inv f) (ordinaryUnit f) _ _ k l (adjoint_square f a b k l e) q

theorem ordinaryPull_boundary {T : ShortComplex (AbSheaf X)} {R : ShortComplex (AbSheaf Y)}
    (hT : T.ShortExact) (hR : R.ShortExact)
    (u : T.X₁ ⟶ (push f).obj R.X₁) (v : T.X₂ ⟶ (push f).obj R.X₂)
    (w : T.X₃ ⟶ (push f).obj R.X₃) (hu : T.f ≫ v = u ≫ (push f).map R.f)
    (hv : T.g ≫ w = v ≫ (push f).map R.g) (q : ℕ) :
    derivedBoundary (evaluate (⊤ : Opens X)) hT q ≫ ordinaryPull f u (q+1) =
      ordinaryPull f w q ≫ derivedBoundary (evaluate (⊤ : Opens Y)) hR q :=
  DerivedAcross.map_boundary (inv f) (ordinaryUnit f) hT hR
    (ShortComplex.homMk (adjoint f u) (adjoint f v) (adjoint f w)
      (adjoint_square f u v T.f R.f hu) (adjoint_square f v w T.g R.g hv)) q

end ANNS.ChapterII.SheafModules.AbelianSupports

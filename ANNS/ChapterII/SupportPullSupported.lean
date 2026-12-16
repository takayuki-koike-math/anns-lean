module

public import ANNS.ChapterII.SupportPullSections
public import ANNS.ChapterII.DerivedAcrossMap

/-! # ANNS II.3.69–73, II.3.79. Pullback on supported cohomology and its compatibility with the connecting map. -/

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


variable (h : Pulls f Φ Ψ)
variable (a : F ⟶ (push f).obj G)

def supportedPull (q : ℕ) : (H Φ q).obj F ⟶ (H Ψ q).obj G :=
  DerivedAcross.map (inv f) (supportedUnit f h) (adjoint f a) q

theorem supportedPull_section :
    (supportedUnit f h).app F ≫ (Γ Ψ).map (adjoint f a) = onSections f h a := by
  ext s
  exact injective Ψ G (sec_unit f a ⊤ (includeSections Φ F s)).symm

theorem supportedPull_zero :
    supportedPull f h a 0 ≫ (Γ Ψ).rightDerivedZeroIsoSelf.hom.app G =
      (Γ Φ).rightDerivedZeroIsoSelf.hom.app F ≫ onSections f h a := by
  rw [supportedPull,DerivedAcross.map_zero,supportedPull_section]

theorem supportedPull_base :
    (Γ Φ).toRightDerivedZero.app F ≫ supportedPull f h a 0 =
      onSections f h a ≫ (Γ Ψ).toRightDerivedZero.app G := by
  rw [supportedPull,DerivedAcross.map_base,← Category.assoc,supportedPull_section]

theorem supportedPull_square (b : F' ⟶ (push f).obj G')
    (k : F ⟶ F') (l : G ⟶ G') (e : k ≫ b = a ≫ (push f).map l) (q : ℕ) :
    (H Φ q).map k ≫ supportedPull f h b q = supportedPull f h a q ≫ (H Ψ q).map l :=
  DerivedAcross.map_natural (inv f) (supportedUnit f h) _ _ k l (adjoint_square f a b k l e) q

theorem supportedPull_boundary {T : ShortComplex (AbSheaf X)} {R : ShortComplex (AbSheaf Y)}
    (hT : T.ShortExact) (hR : R.ShortExact)
    (u : T.X₁ ⟶ (push f).obj R.X₁) (v : T.X₂ ⟶ (push f).obj R.X₂)
    (w : T.X₃ ⟶ (push f).obj R.X₃) (hu : T.f ≫ v = u ≫ (push f).map R.f)
    (hv : T.g ≫ w = v ≫ (push f).map R.g) (q : ℕ) :
    derivedBoundary (Γ Φ) hT q ≫ supportedPull f h u (q+1) =
      supportedPull f h w q ≫ derivedBoundary (Γ Ψ) hR q :=
  DerivedAcross.map_boundary (inv f) (supportedUnit f h) hT hR
    (ShortComplex.homMk (adjoint f u) (adjoint f v) (adjoint f w)
      (adjoint_square f u v T.f R.f hu) (adjoint_square f v w T.g R.g hv)) q

end ANNS.ChapterII.SheafModules.AbelianSupports

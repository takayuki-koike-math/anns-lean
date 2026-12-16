module

public import ANNS.ChapterII.SupportPullSupported
public import ANNS.ChapterII.SupportPullOrdinary

/-! # ANNS II.3.69–73, II.3.79. Changing supports before or after pullback. -/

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


variable (h : Pulls f Φ Ψ) (a : F ⟶ (push f).obj G)

theorem pull_enlarge (h' : Pulls f Φ' Ψ') (i : Φ.sets ⊆ Φ'.sets) (j : Ψ.sets ⊆ Ψ'.sets)
    (q : ℕ) :
    (map i q).app F ≫ supportedPull f h' a q =
      supportedPull f h a q ≫ (map j q).app G :=
  DerivedAcross.map_change (inv f) (supportedUnit f h) (supportedUnit f h')
    (enlarge i) (enlarge j) (fun _ ↦ rfl) (adjoint f a) q

theorem pull_forget (q : ℕ) :
    (toOrdinary Φ q).app F ≫ ordinaryPull f a q =
      supportedPull f h a q ≫ (toOrdinary Ψ q).app G :=
  DerivedAcross.map_change (inv f) (supportedUnit f h) (ordinaryUnit f)
    (discard Φ) (discard Ψ) (fun _ ↦ rfl) (adjoint f a) q

theorem pull_surjective_boundary (S : ShortComplex (AbSheaf X)) (hs : S.ShortExact)
    [Injective S.X₂] (q : ℕ) :
    Function.Surjective (derivedBoundary (Γ Φ) hs q) :=
  (AddCommGrpCat.epi_iff_surjective _).mp (DerivedSquare.boundary_epi hs q)

theorem ordinary_surjective_boundary (S : ShortComplex (AbSheaf X)) (hs : S.ShortExact)
    [Injective S.X₂] (q : ℕ) :
    Function.Surjective (derivedBoundary (evaluate (⊤ : Opens X)) hs q) :=
  (AddCommGrpCat.epi_iff_surjective _).mp (DerivedSquare.boundary_epi hs q)

end ANNS.ChapterII.SheafModules.AbelianSupports

module

public import ANNS.ChapterII.MilnorSequence
public import ANNS.ChapterII.ProjectiveCechBridge

/-! # ANNS II.3.119. Čech form of the Milnor short exact sequence (90) -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

attribute [local instance] enough_towers

def transfer {L M N L' M' N' : AddCommGrpCat.{u}}
    (a : L ≅ L') (b : M ≅ M') (c : N ≅ N') (i : L ⟶ M) (p : M ⟶ N) (w : i ≫ p = 0) :
    ShortComplex.mk i p w ≅ ShortComplex.mk (a.inv ≫ i ≫ b.hom) (b.inv ≫ p ≫ c.hom)
      (by simp [reassoc_of% w]) :=
  ShortComplex.isoMk a b c (by simp) (by simp)

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X)

/-- With assumption (A) alone. Neither (B) nor a Leray condition is needed. -/
theorem equation_90 (q : ℕ) (hA : ∀ n, ML (D ⋙ cochains U n)) :
    ∃ (i : derived (D ⋙ classes U q) ⟶ (classes U (q+1)).obj (limit D))
      (p : (classes U (q+1)).obj (limit D) ⟶ limit (D ⋙ classes U (q+1)))
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  obtain ⟨i,p,w,hs,_,_⟩ := equation_88 (towerComplex U D) q hA
  let a := (inverseLimit.rightDerived 1).mapIso (towerClassesIso U D q)
  let b := towerMiddleIso U D (q+1)
  let c := inverseLimit.mapIso (towerClassesIso U D (q+1))
  exact ⟨_,_,_,ShortComplex.shortExact_of_iso (transfer a b c i p w) hs⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

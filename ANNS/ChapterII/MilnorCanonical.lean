module

public import ANNS.ChapterII.MilnorProjection

/-! # ANNS II.3.119. The canonical last arrow in (90) -/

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

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X)

/-- Under (A), the last arrow of (90) is the canonical comparison with the
limit of the Čech groups, even if assumption (B) fails. -/
theorem equation_90_canonical (q : ℕ) (hA : ∀ n, ML (D ⋙ cochains U n)) :
    ∃ (i : derived (D ⋙ classes U q) ⟶ (classes U (q+1)).obj (limit D))
      (w : i ≫ compare U D (q+1) = 0),
      (ShortComplex.mk i (compare U D (q+1)) w).ShortExact := by
  obtain ⟨i,p,w,hs,_,hp⟩ := equation_88 (towerComplex U D) q hA
  let a := (inverseLimit.rightDerived 1).mapIso (towerClassesIso U D q)
  let b := towerMiddleIso U D (q+1)
  let c := inverseLimit.mapIso (towerClassesIso U D (q+1))
  have he : p ≫ c.hom = b.hom ≫ compare U D (q+1) :=
    comparison_transport U D _ p (fun j ↦ milnor_projection _ _ j p hp)
  have hz : (a.inv ≫ i ≫ b.hom) ≫ compare U D (q+1) = 0 := by
    rw [Category.assoc,Category.assoc,← he,← Category.assoc i,w,zero_comp,comp_zero]
  let f : ShortComplex.mk i p w ≅ ShortComplex.mk _ _ hz :=
    ShortComplex.isoMk a b c (by simp) (by simpa using he.symm)
  exact ⟨_,hz,ShortComplex.shortExact_of_iso f hs⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

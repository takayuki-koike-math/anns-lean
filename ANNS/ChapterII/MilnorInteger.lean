module

public import ANNS.ChapterII.TowerResolution
public import ANNS.ChapterII.MilnorCech
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-! # ANNS II.3.119. Equation (88) in every integer degree -/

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
open ComplexShape

def shiftOne (K : ZComplex.{u}) (q : ℤ) :
    (K.restriction (embeddingUpIntGE (q-1))).homology 1 ≅ K.homology q :=
  K.restrictionHomologyIso (embeddingUpIntGE (q-1)) 0 1 2 (by simp) (by simp)
    (i' := q-1) (j' := q) (k' := q+1) (by simp) (by simp) (by simp; omega) (by simp) (by simp)

def shiftTwo {C : Type (u+1)} [Category.{u} C] [Abelian C]
    (K : CochainComplex C ℤ) (q : ℤ) :
    (K.restriction (embeddingUpIntGE (q-1))).homology 2 ≅ K.homology (q+1) :=
  K.restrictionHomologyIso (embeddingUpIntGE (q-1)) 1 2 3 (by simp) (by simp)
    (i' := q) (j' := q+1) (k' := q+2) (by simp) (by simp; omega) (by simp; omega)
      (by simp) (by simp; omega)

/-- The exact sequence involves only four consecutive degrees. The bounded
below hypothesis is needed separately for the injective replacement. -/
theorem equation_88_int (K : ZComplex.{u}) (q : ℤ) (h : ∀ i, ML (K.X i)) :
    ∃ (i : derived (K.homology q) ⟶ (termLimit K).homology (q+1))
      (p : (termLimit K).homology (q+1) ⟶ inverseLimit.obj (K.homology (q+1)))
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact := by
  let L := K.restriction (embeddingUpIntGE (q-1))
  have hl (n : ℕ) : ML (L.X n) := h _
  obtain ⟨i,p,w,hs,_,_⟩ := equation_88 L 1 hl
  let a := (inverseLimit.rightDerived 1).mapIso (shiftOne K q)
  let b := shiftTwo (termLimit K) q
  let c := inverseLimit.mapIso (shiftTwo K q)
  exact ⟨_,_,_,ShortComplex.shortExact_of_iso (transfer a b c i p w) hs⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

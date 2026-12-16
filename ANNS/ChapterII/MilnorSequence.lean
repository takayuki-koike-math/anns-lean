module

public import ANNS.ChapterII.MilnorCycleSequence

/-! # ANNS II.3.119. Milnor exact sequence for countable systems of cochain complexes -/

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
variable (K : CochainComplex objects.{u} ℕ) (q : ℕ)

abbrev derived (A : objects.{u}) := (inverseLimit.rightDerived 1).obj A

/-- Equation (88). Encode a tower of complexes as a complex in the category
of towers. The two identities characterize both arrows by their values on
boundaries and cycles. No Mittag-Leffler condition is imposed on cohomology. -/
theorem equation_88 (h : ∀ i, ML (K.X i)) :
    ∃ (i : derived (K.homology q) ⟶ (together K).homology (q+1))
      (p : (together K).homology (q+1) ⟶ inverseLimit.obj (K.homology (q+1)))
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact ∧
      connectingZero inverseLimit (boundary_exact K q) ≫ (cycleIso K q h).hom ≫ i =
        inverseLimit.map (includeB K (q+1)) ≫ quotientMap K (q+1) ∧
      quotientMap K (q+1) ≫ p = inverseLimit.map (K.homologyπ (q+1)) := by
  have hd := (proposition_3_47_iii_zero inverseLimit (boundary_exact K q)).2.2.1
  have hm := (proposition_3_47_iii_zero inverseLimit (cocycle_exact K (q+1))).1
  have hc := (proposition_3_47_iii_zero inverseLimit (cocycle_exact K (q+1))).2.1
  have := connectingZero_epi inverseLimit (boundary_exact K q) (ml_acyclic _ (h q))
  have he : Epi (inverseLimit.map (K.homologyπ (q+1))) :=
    limit_epi (cocycle_exact K (q+1)) (ml_boundaries K _ h)
  let e := cycleIso K q h
  have hj : ExactPair (inverseLimit.map (projectB K (q+1)))
      (connectingZero inverseLimit (boundary_exact K q) ≫ e.hom) := by
    refine hd.transport (Iso.refl _) (Iso.refl _) e.symm ?_ ?_
    · simp [boundaryRow]
    · simp
  obtain ⟨i,p,w,hs,hi,hp⟩ := splice (c := inverseLimit.map (K.homologyπ (q+1))) hj hc
    (quotient_exact K q)
  exact ⟨i,p,w,hs,(Category.assoc _ _ _).symm.trans hi,hp⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

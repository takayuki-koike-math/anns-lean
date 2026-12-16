module

public import ANNS.ChapterII.MilnorRows
public import ANNS.ChapterII.LeftExactCycles

/-! # ANNS II.3.119. The derived limit of the cycles and the quotient by boundaries -/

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

open ResolutionCycles

theorem ml_boundaries (h : ∀ i, ML (K.X i)) : ML (boundaries K q) :=
  ml_quotient (projectB K q) (h _)

def cycleIso (h : ∀ i, ML (K.X i)) :
    (inverseLimit.rightDerived 1).obj (K.cycles q) ≅
      (inverseLimit.rightDerived 1).obj (K.homology q) := by
  let s := cocycle_exact K q
  obtain ⟨e,f,_⟩ := proposition_3_47_iii inverseLimit s 1
  have := e.mono (first_derived_vanishes _ (ml_boundaries K q h))
  have := f.epi (derived_above_one _ 0)
  have := isIso_of_mono_of_epi ((inverseLimit.rightDerived 1).map (cocycleRow K q).g)
  exact asIso ((inverseLimit.rightDerived 1).map (cocycleRow K q).g)

abbrev together := applied inverseLimit K

def quotientMap : inverseLimit.obj (K.cycles q) ⟶ (together K).homology q :=
  (cyclesComparison inverseLimit K q).hom ≫ (together K).homologyπ q

instance quotient_epi : Epi (quotientMap K q) := by
  unfold quotientMap
  infer_instance

theorem quotient_exact :
    ExactPair (inverseLimit.map (projectB K (q+1)) ≫ inverseLimit.map (includeB K (q+1)))
      (quotientMap K (q+1)) := by
  have e : inverseLimit.map (projectB K (q+1)) ≫ inverseLimit.map (includeB K (q+1)) =
      inverseLimit.map (K.toCycles q (q+1)) := by
    rw [← inverseLimit.map_comp]
    simp [projectB,includeB,intoCycles]
  rw [e]
  let L := together K
  refine ExactPair.transport (f' := L.toCycles q (q+1)) (g' := L.homologyπ (q+1)) ?_
    (Iso.refl _) (cyclesComparison inverseLimit K (q+1)) (Iso.refl _) ?_ ?_
  · exact ⟨_,ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (L.toCycles_comp_homologyπ q (q+1)))
      (L.homologyIsCokernel q (q+1) (by simp))⟩
  · rw [Iso.refl_hom,Category.id_comp]
    exact toCycles_comparison inverseLimit K q
  · exact Category.comp_id _

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

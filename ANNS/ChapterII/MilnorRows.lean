module

public import ANNS.ChapterII.MilnorSplice
public import ANNS.ChapterII.ResolutionCycles

/-! # ANNS II.3.119. Cycles and boundaries of a complex of towers -/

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

abbrev intoCycles := K.toCycles (q-1) q
abbrev boundaries := Limits.image (intoCycles K q)
abbrev includeB := Limits.image.ι (intoCycles K q)
abbrev projectB := factorThruImage (intoCycles K q)

def cocycleRow : ShortComplex objects.{u} :=
  ShortComplex.mk (includeB K q) (K.homologyπ q) (by
    rw [← cancel_epi (projectB K q),← Category.assoc]
    simp [projectB,includeB,intoCycles])

def boundaryRow : ShortComplex objects.{u} :=
  ShortComplex.mk (K.iCycles q) (projectB K (q+1)) (by
    rw [← cancel_mono (includeB K (q+1)),Category.assoc,zero_comp]
    simp [projectB,includeB,intoCycles]
    exact (ResolutionCycles.row K q).zero)

theorem cocycle_exact : (cocycleRow K q).ShortExact := by
  let A := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (q-1) q)
  let f : A ⟶ cocycleRow K q :=
    { τ₁ := projectB K q
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [A,cocycleRow,projectB,includeB,intoCycles]
      comm₂₃ := by simp [A,cocycleRow] }
  have : Epi f.τ₁ := inferInstanceAs (Epi (projectB K q))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 (K.cycles q)))
  have : Mono f.τ₃ := inferInstanceAs (Mono (𝟙 (K.homology q)))
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp
    (ShortComplex.exact_of_g_is_cokernel A (K.homologyIsCokernel (q-1) q (by cases q <;> simp))))
    (inferInstanceAs (Mono (includeB K q))) (inferInstanceAs (Epi (K.homologyπ q)))

theorem boundary_exact : (boundaryRow K q).ShortExact := by
  let f : boundaryRow K q ⟶ ResolutionCycles.row K q :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := includeB K (q+1)
      comm₁₂ := by simp [ResolutionCycles.row,boundaryRow]
      comm₂₃ := by simp [ResolutionCycles.row,boundaryRow,projectB,includeB,intoCycles] }
  have : Epi f.τ₁ := inferInstanceAs (Epi (𝟙 (K.cycles q)))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X q)))
  have : Mono f.τ₃ := inferInstanceAs (Mono (includeB K (q+1)))
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr
    (ResolutionCycles.row_exact K q)) (inferInstanceAs (Mono (K.iCycles q)))
    (inferInstanceAs (Epi (projectB K (q+1))))

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

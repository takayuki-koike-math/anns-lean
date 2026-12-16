module

public import ANNS.ChapterII.TowerDimension
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # ANNS II.3.119. Termwise limit of a Mittag-Leffler acyclic complex of towers -/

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

abbrev ZComplex := CochainComplex objects.{u} ℤ

variable (K : ZComplex.{u})

abbrev termLimit := (inverseLimit.mapHomologicalComplex _).obj K

def zRow (q : ℤ) := ShortComplex.mk (K.iCycles q) (K.toCycles q (q+1)) (by
  rw [← cancel_mono (K.iCycles (q+1)),Category.assoc,toCycles_i,iCycles_d,zero_comp])

theorem z_exact (q : ℤ) : (zRow K q).Exact := by
  let T := ShortComplex.mk _ _ (K.iCycles_d q (q+1))
  let f : zRow K q ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := K.iCycles (q+1)
      comm₁₂ := by simp [zRow,T]
      comm₂₃ := by simp [zRow,T] }
  have : Epi f.τ₁ := inferInstanceAs (Epi (𝟙 (K.cycles q)))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X q)))
  have : Mono f.τ₃ := inferInstanceAs (Mono (K.iCycles (q+1)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr
    (ShortComplex.exact_of_f_is_kernel T (K.cyclesIsKernel q (q+1) (by simp)))

theorem z_epi (h : K.Acyclic) (q : ℤ) : Epi (K.toCycles (q-1) q) := by
  have hf := (K.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)).mp (h q)
  have := hf.epi_toCycles
  let e := K.cyclesIsoSc' (q-1) q (q+1) (by simp) (by simp)
  have he : K.toCycles (q-1) q = (K.sc' (q-1) q (q+1)).toCycles ≫ e.inv := by
    rw [← K.toCycles_cyclesIsoSc'_hom (q-1) q (q+1) (by simp) (by simp)]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  infer_instance

theorem z_short (h : K.Acyclic) (q : ℤ) : (zRow K q).ShortExact := by
  have e : Epi (K.toCycles q (q+1)) := by
    have a := z_epi K h (q+1)
    rw [add_sub_cancel_right] at a
    exact a
  exact ShortComplex.ShortExact.mk' (z_exact K q) (inferInstanceAs (Mono (K.iCycles q))) e

theorem acyclic_limit (h : K.Acyclic) (hl : ∀ q, ML (K.X q)) : (termLimit K).Acyclic := by
  intro q
  have hp (j : ℤ) : Epi (inverseLimit.map (K.toCycles j (j+1))) := by
    have := z_epi K h j
    exact limit_epi (z_short K h j) (ml_quotient (K.toCycles (j-1) j) (hl _))
  have he : Epi (inverseLimit.map (K.toCycles (q-1) q)) := by
    have a := hp (q-1)
    rw [sub_add_cancel] at a
    exact a
  let T := ShortComplex.mk _ _ (K.iCycles_d q (q+1))
  have hm : Mono T.f := inferInstanceAs (Mono (K.iCycles q))
  have ht := (ShortComplex.exact_of_f_is_kernel T (K.cyclesIsKernel q (q+1) (by simp))).map_of_mono_of_preservesKernel inverseLimit
  let L := termLimit K
  let f : L.sc' (q-1) q (q+1) ⟶ T.map inverseLimit :=
    { τ₁ := inverseLimit.map (K.toCycles (q-1) q)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change inverseLimit.map _ ≫ inverseLimit.map (K.iCycles q) = inverseLimit.map _ ≫ 𝟙 _
        rw [← inverseLimit.map_comp,toCycles_i,Category.comp_id]
      comm₂₃ := by rw [Category.id_comp,Category.comp_id]; rfl }
  have : Epi f.τ₁ := he
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 (L.X q)))
  have : Mono f.τ₃ := inferInstanceAs (Mono (𝟙 (L.X (q+1))))
  exact (L.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr (ht hm inferInstance))

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII

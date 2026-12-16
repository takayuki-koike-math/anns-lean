module

public import ANNS.ChapterII.ExactTransport

/-! # ANNS II.3.49. Cutting an augmented resolution into short exact sequences -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v

namespace ResolutionCycles

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℕ) (i : ℕ)

def row : ShortComplex C := ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1)) (by
  rw [← cancel_mono (K.iCycles (i+1)), Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.iCycles_d, zero_comp])

theorem row_exact : (row K i).Exact := by
  let T := ShortComplex.mk _ _ (K.iCycles_d i (i+1))
  let φ : row K i ⟶ T :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles (i+1)
      comm₁₂ := by simp [row,T]
      comm₂₃ := by simp [row,T] }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _ : K.cycles i ⟶ _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _ : K.X i ⟶ _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles (i+1)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (ShortComplex.exact_of_f_is_kernel T (K.cyclesIsKernel i (i+1) (by simp)))

theorem toCycles_epi (h : K.ExactAt (i+1)) : Epi (K.toCycles i (i+1)) := by
  have ht : (K.sc' i (i+1) (i+1+1)).Exact :=
    (K.exactAt_iff' i (i+1) (i+1+1) (by simp) (by simp)).mp h
  have := ht.epi_toCycles
  let e := K.cyclesIsoSc' i (i+1) (i+1+1) (by simp) (by simp)
  have he : K.toCycles i (i+1) = (K.sc' i (i+1) (i+1+1)).toCycles ≫ e.inv := by
    rw [← K.toCycles_cyclesIsoSc'_hom i (i+1) (i+1+1) (by simp) (by simp)]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  infer_instance

theorem row_shortExact (h : K.ExactAt (i+1)) : (row K i).ShortExact where
  exact := row_exact K i
  mono_f := inferInstanceAs (Mono (K.iCycles i))
  epi_g := toCycles_epi K i h

/-- The augmentation identifies the given object with the zeroth cycles. -/
def augmentationIso {A : C} (a : A ⟶ K.X 0) (ha : Mono a) (h : ExactPair a (K.d 0 1)) :
    A ≅ K.cycles 0 := by
  have hz := h.choose
  have := (CochainComplex.isIso_liftCycles_iff K a hz).mpr ⟨h.choose_spec,ha⟩
  exact asIso (K.liftCycles a 1 (by simp) hz)

end ResolutionCycles

end ANNS.ChapterII

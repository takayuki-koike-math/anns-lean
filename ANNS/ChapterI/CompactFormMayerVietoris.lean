module

public import ANNS.ChapterI.CompactFormInclusions
public import ANNS.ChapterI.CompactSmoothPartitions

/-! # The actual compact-support Mayer-Vietoris short exact sequence

For two open Euclidean domains, extension by zero gives the injective
diagonal and difference maps. A smooth partition constructed by mathlib
splits every compactly supported form, proving surjectivity in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace ANNS.CompactFormInclusion
open CompactDeRham

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E) {p : ℕ}

def weighted (η : Space (F := F) (U ⊔ V) p) (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ U) : Space (F := F) U p :=
  ⟨fun x ↦ ρ x • η x,hρ.smul η.contDiff,
    η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right ρ η),
    (tsupport_smul_subset_left _ _).trans hs⟩

variable [FiniteDimensional ℝ E]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem two_partition {K : Set E} (hK : IsCompact K) (hcover : K ⊆ (U : Set E) ∪ V) :
    ∃ ρ σ : E → ℝ,ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ σ ∧ tsupport ρ ⊆ U ∧
      tsupport σ ⊆ V ∧ ∀ x ∈ K,ρ x+σ x=1 := by
  classical
  let O : Bool → Set E := fun b ↦ if b then U else V
  have ho : ∀ b,IsOpen (O b) := by
    intro b
    cases b
    · exact V.isOpen
    · exact U.isOpen
  have hc : K ⊆ ⋃ b,O b := by
    intro x hx
    rcases hcover hx with hU | hV
    · exact mem_iUnion.mpr ⟨true,hU⟩
    · exact mem_iUnion.mpr ⟨false,hV⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hK.isClosed O ho hc
  refine ⟨P true,P false,contMDiff_iff_contDiff.mp (P true).contMDiff,
    contMDiff_iff_contDiff.mp (P false).contMDiff,hP true,hP false,?_⟩
  intro x hx
  have h := P.sum_finsupport' x hx (Finset.subset_univ _)
  simpa [add_comm] using h

theorem difference_surjective (p : ℕ) : Surjective (difference (F := F) U V p) := by
  intro η
  obtain ⟨ρ,σ,hρ,hσ,hU,hV,h1⟩ := two_partition U V η.hasCompactSupport η.tsupport_subset
  let a := weighted U V η ρ hρ hU
  let b : Space (F := F) V p :=
    ⟨fun x ↦ σ x • η x,hσ.smul η.contDiff,
      η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right σ η),
      (tsupport_smul_subset_left _ _).trans hV⟩
  refine ⟨(a,-b),?_⟩
  apply TestFunction.ext
  intro x
  change ρ x • η x- -(σ x • η x)=η x
  by_cases hx : x ∈ tsupport η
  · rw [sub_neg_eq_add,← add_smul,h1 x hx,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

theorem mayer_vietoris_short_exact (p : ℕ) :
    Injective (diagonal (F := F) U V p) ∧
      (diagonal (F := F) U V p).range=(difference (F := F) U V p).ker ∧
      Surjective (difference (F := F) U V p) :=
  ⟨diagonal_injective U V p,range_diagonal U V p,difference_surjective U V p⟩

end ANNS.CompactFormInclusion

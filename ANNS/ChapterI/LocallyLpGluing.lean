module

public import ANNS.ChapterI.AECompatibleFamilies
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Gluing actual local Lp quotient spaces, toward ANNS I.8.15 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace ANNS.AEGluing

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Countable ι] (μ : Measure X) (U : ι → Set X) (p : ℝ≥0∞)

def locallyLpCompatible : Submodule ℂ (compatible μ U) where
  carrier := {f | ∀ i,f.val i ∈ LocalLp.classes p μ (U i)}
  zero_mem' i := (LocalLp.classes p μ (U i)).zero_mem
  add_mem' hf hg i := (LocalLp.classes p μ (U i)).add_mem (hf i) (hg i)
  smul_mem' a _ hf i := (LocalLp.classes p μ (U i)).smul_mem a (hf i)

omit [OpensMeasurableSpace X] [Countable ι] in
theorem restrictFamily_mem_locallyLp_iff (hU : ∀ i,IsOpen (U i))
    (f : X →ₘ[μ.restrict (⋃ i,U i)] ℂ) :
    restrictFamily μ U f ∈ locallyLpCompatible μ U p ↔ f ∈ LocalLp.classes p μ (⋃ i,U i) := by
  change (∀ i,LocalLp.On (restrict μ (subset_iUnion U i) f) p μ (U i)) ↔ LocalLp.On f p μ (⋃ i,U i)
  have he (i : ι) : LocalLp.On (restrict μ (subset_iUnion U i) f) p μ (U i) ↔
      LocalLp.On f p μ (U i) := LocalLp.on_congr (restrict_coe μ (subset_iUnion U i) f)
  simp_rw [he]
  exact (LocalLp.on_iff_open_cover U hU (fun i ↦ subset_iUnion U i)
    (fun _ hx ↦ mem_iUnion.mp hx)).symm

/-- The global local-Lp quotient is exactly the vector space of compatible local-Lp classes. -/
def coverLpEquiv (hU : ∀ i,IsOpen (U i)) :
    LocalLp.classes p μ (⋃ i,U i) ≃ₗ[ℂ] locallyLpCompatible μ U p :=
  (coverEquiv μ U (fun i ↦ (hU i).measurableSet)).ofSubmodules
    (LocalLp.classes p μ (⋃ i,U i)) (locallyLpCompatible μ U p) (by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (restrictFamily_mem_locallyLp_iff μ U p hU g).mpr hg
      · intro hf
        obtain ⟨g,rfl⟩ := (coverEquiv μ U (fun i ↦ (hU i).measurableSet)).surjective f
        exact ⟨g,(restrictFamily_mem_locallyLp_iff μ U p hU g).mp hf,rfl⟩)

end ANNS.AEGluing

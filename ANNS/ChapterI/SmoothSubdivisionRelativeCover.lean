module

public import ANNS.ChapterI.SmallSingularRelativeCover
public import ANNS.ChapterI.SmoothSubdivisionSmall
public import ANNS.ChapterI.SmoothSingularInSubset

/-! # Actual smooth small chains for a relative open cover

The same ordinary affine subdivisions and homotopies are restricted to
smooth simplices with image in the subset. No smoothing or excision
theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSubdivision
open SimplicialCochains SubcomplexChains SmoothSingular

universe u v w z
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (W : Set M)

theorem subdivision_preserves_subset (n : ℕ) {x : Chains E M n}
    (hx : x ∈ chains (inSubset E M W) n) : subdivision E M n x ∈ chains (inSubset E M W) n := by
  apply (inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.inSubset M W) n _).mpr
  rw [inclusion_subdivision]
  exact SingularSubdivision.subdivision_preserves_subset M W n
    ((inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.inSubset M W) n x).mp hx)

theorem correction_preserves_subset (n : ℕ) {x : Chains E M n}
    (hx : x ∈ chains (inSubset E M W) n) : correction E M n x ∈ chains (inSubset E M W) (n+1) := by
  apply (inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.inSubset M W) (n+1) _).mpr
  rw [inclusion_correction]
  exact SingularSubdivision.correction_preserves_subset M W n
    ((inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.inSubset M W) n x).mp hx)

variable {κ : Type w} (U : κ → Set M) (hU : ∀ i,IsOpen (U i))
    (hcover : ∀ x ∈ W,∃ i,x ∈ U i)

include hU hcover in
theorem relative_eventually_small_generator (n : ℕ) (σ : (subsetSimplicial E M W) _⦋n⦌) :
    ∃ N,((subdivision E M n)^N) (SimplicialChains.generator (simplicial E M) σ.val) ∈
      chains (cover E M U) n := by
  obtain ⟨N,hN⟩ := SingularSubdivision.eventually_small_generator_relative M U hU n σ.val.val
    (fun x ↦ hcover _ ((SmoothSingular.mem_inSubset_iff W _ σ.val).mp σ.property x))
  refine ⟨N,(inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) n _).mpr ?_⟩
  rw [inclusion_subdivision_pow]
  change ((SingularSubdivision.subdivision M n)^N)
    (SimplicialChains.pushforward (subcomplex E M).ι n
      (SimplicialChains.generator (simplicial E M) σ.val)) ∈ chains (SmallSingular.cover M U) n
  rw [SimplicialChains.pushforward_generator]
  exact hN

def relativeData : SubcomplexSubdivision.Data ((cover E M U).preimage (inSubset E M W).ι) :=
  relativeSubdivisionData (inSubset E M W) (subdivisionMap E M)
    (fun n _ hx ↦ subdivision_preserves_subset E M W n hx) (subdivisionHomotopy E M)
    (by intro n x hx; rw [subdivisionHomotopy_component]; exact correction_preserves_subset E M W n hx)
    (cover E M U) (fun n _ hx ↦ subdivision_preserves E M U n hx)
    (by intro n x hx; rw [subdivisionHomotopy_component]; exact correction_preserves E M U n hx)
    (relative_eventually_small_generator E M W U hU hcover)

include hU hcover in
theorem relative_inclusion_homology_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap ((cover E M U).preimage (inSubset E M W).ι).ι
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  SubcomplexSubdivision.inclusion_homology_bijective _ (relativeData E M W U hU hcover) n

include hU hcover in
theorem relative_restriction_bijective (F : Type z) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Function.Bijective (cohomologyPullback F ((cover E M U).preimage (inSubset E M W).ι).ι n) :=
  cohomologyPullback_bijective_of_homology F _ n (relative_inclusion_homology_bijective E M W U hU hcover n)

end ANNS.SmoothSubdivision

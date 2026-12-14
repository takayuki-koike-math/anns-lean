module

public import ANNS.ChapterI.SingularSubdivisionRelativeSmall
public import ANNS.ChapterI.SubcomplexSubdivisionRestriction
public import ANNS.ChapterI.SimplicialUniversalCoefficients

/-! # Actual ordinary small chains for an open cover of a subset

No openness of the subset is needed. Openness is needed for the covering
sets in the ambient space, and the cover is required only on the subset.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SingularSubdivision
open SimplicialCochains SubcomplexChains SmallSingular

universe u v
variable (X : Type u) [TopologicalSpace X] (W : Set X)

theorem subdivision_preserves_subset (n : ℕ) {x : Chains X n} (hx : x ∈ chains (inSubset X W) n) :
    subdivision X n x ∈ chains (inSubset X W) n := by
  have he : cover X (fun _ : Unit ↦ W)=inSubset X W := by simp [cover]
  have h := subdivision_preserves X (fun _ : Unit ↦ W) n (x := x)
  rw [he] at h
  exact h hx

theorem correction_preserves_subset (n : ℕ) {x : Chains X n} (hx : x ∈ chains (inSubset X W) n) :
    correction X n x ∈ chains (inSubset X W) (n+1) := by
  have he : cover X (fun _ : Unit ↦ W)=inSubset X W := by simp [cover]
  have h := correction_preserves X (fun _ : Unit ↦ W) n (x := x)
  rw [he] at h
  exact h hx

variable {κ : Type v} (U : κ → Set X) (hU : ∀ i,IsOpen (U i))
    (hcover : ∀ x ∈ W,∃ i,x ∈ U i)

def relativeData : SubcomplexSubdivision.Data ((cover X U).preimage (inSubset X W).ι) :=
  relativeSubdivisionData (inSubset X W) (subdivisionMap X)
    (fun n _ hx ↦ subdivision_preserves_subset X W n hx) (subdivisionHomotopy X)
    (by intro n x hx; rw [subdivisionHomotopy_component]; exact correction_preserves_subset X W n hx)
    (cover X U) (fun n _ hx ↦ subdivision_preserves X U n hx)
    (by intro n x hx; rw [subdivisionHomotopy_component]; exact correction_preserves X U n hx)
    (by
      intro n σ
      exact eventually_small_generator_relative X U hU n σ.val
        (fun x ↦ hcover _ ((mem_inSubset_iff X W _ σ.val).mp σ.property x)))

end ANNS.SingularSubdivision

namespace ANNS.SmallSingular
open SimplicialCochains
universe u v w
variable (X : Type u) [TopologicalSpace X] (W : Set X) {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x ∈ W,∃ i,x ∈ U i)

include hU hcover in
theorem relative_inclusion_homology_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap ((cover X U).preimage (inSubset X W).ι).ι
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  SubcomplexSubdivision.inclusion_homology_bijective _
    (SingularSubdivision.relativeData X W U hU hcover) n

include hU hcover in
theorem relative_restriction_bijective (F : Type w) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Function.Bijective (cohomologyPullback F ((cover X U).preimage (inSubset X W).ι).ι n) :=
  cohomologyPullback_bijective_of_homology F _ n (relative_inclusion_homology_bijective X W U hU hcover n)

end ANNS.SmallSingular

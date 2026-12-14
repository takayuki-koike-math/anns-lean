module

public import ANNS.ChapterI.SingularChainCoefficients
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-! # I.7.24 and I.8.54: the actual small singular simplicial subcomplex

A simplex is small if its entire image lies in one member of the given
cover. This is a genuine subcomplex of mathlib's singular simplicial set,
not a replacement of the ordinary singular complex by a Cech complex.
No subdivision or quasi-isomorphism conclusion is assumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set
open scoped Simplicial

namespace ANNS.SmallSingular

universe u
variable (X : Type u) [TopologicalSpace X]

abbrev singular : SSet.{u} := TopCat.toSSet.obj (TopCat.of X)

def subsetInclusion (U : Set X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def inSubset (U : Set X) : (singular X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subsetInclusion X U))

theorem mem_inSubset_iff (U : Set X) (a : SimplexCategoryᵒᵖ) (s : (singular X).obj a) :
    s ∈ (inSubset X U).obj a ↔ ∀ x,s.down.hom x ∈ U := by
  constructor
  · rintro ⟨t,rfl⟩ x
    exact (t.down.hom x).property
  · intro hs
    refine ⟨ULift.up (TopCat.ofHom ⟨fun x ↦ ⟨s.down.hom x,hs x⟩,s.down.hom.continuous.subtype_mk _⟩),?_⟩
    apply ULift.ext
    apply TopCat.hom_ext
    rfl

theorem inSubset_mono {U V : Set X} (h : U ⊆ V) : inSubset X U ≤ inSubset X V := by
  intro a s hs
  exact (mem_inSubset_iff X V a s).mpr (fun x ↦ h ((mem_inSubset_iff X U a s).mp hs x))

theorem inSubset_inter (U V : Set X) : inSubset X (U ∩ V)=inSubset X U ⊓ inSubset X V := by
  ext a s
  change s ∈ (inSubset X (U ∩ V)).obj a ↔
    s ∈ (inSubset X U).obj a ∧ s ∈ (inSubset X V).obj a
  rw [mem_inSubset_iff,mem_inSubset_iff,mem_inSubset_iff]
  exact forall_and

theorem inSubset_univ : inSubset X Set.univ=⊤ := by
  ext a s
  simp [mem_inSubset_iff]

def cover {κ : Type*} (U : κ → Set X) : (singular X).Subcomplex := ⨆ i,inSubset X (U i)

theorem mem_cover_iff {κ : Type*} (U : κ → Set X) (a : SimplexCategoryᵒᵖ)
    (s : (singular X).obj a) : s ∈ (cover X U).obj a ↔ ∃ i,∀ x,s.down.hom x ∈ U i := by
  simp [cover,mem_inSubset_iff]

theorem inSubset_le_cover {κ : Type*} (U : κ → Set X) (i : κ) :
    inSubset X (U i) ≤ cover X U := le_iSup (fun i ↦ inSubset X (U i)) i

theorem cover_refinement {κ τ : Type*} (U : κ → Set X) (V : τ → Set X)
    (f : κ → τ) (hf : ∀ i,U i ⊆ V (f i)) : cover X U ≤ cover X V := by
  apply iSup_le
  intro i
  exact (inSubset_mono X (hf i)).trans (inSubset_le_cover X V (f i))

def refinementMap {κ τ : Type*} (U : κ → Set X) (V : τ → Set X)
    (f : κ → τ) (hf : ∀ i,U i ⊆ V (f i)) :
    (cover X U : SSet) ⟶ (cover X V : SSet) := SSet.Subcomplex.homOfLE (cover_refinement X U V f hf)

theorem refinementMap_augmentation {κ τ : Type*} (U : κ → Set X) (V : τ → Set X)
    (f : κ → τ) (hf : ∀ i,U i ⊆ V (f i)) :
    refinementMap X U V f hf ≫ (cover X V).ι=(cover X U).ι := rfl

end ANNS.SmallSingular

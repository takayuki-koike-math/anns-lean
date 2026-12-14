module

public import ANNS.ChapterI.SmoothSingularOrdinaryFaces

/-! # Smooth singular simplices whose entire image lies in a given subset -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSingular

universe u v
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def inSubset (U : Set M) : (simplicial E M).Subcomplex :=
  (SmallSingular.inSubset M U).preimage (subcomplex E M).ι

abbrev subsetSimplicial (U : Set M) : SSet.{u} := inSubset E M U

variable {E M}

theorem mem_inSubset_iff (U : Set M) (a : SimplexCategoryᵒᵖ) (s : (simplicial E M).obj a) :
    s ∈ (inSubset E M U).obj a ↔ ∀ x,s.val.down.hom x ∈ U :=
  SmallSingular.mem_inSubset_iff M U a s.val

def simplexOfSubset {U : Set M} {n : ℕ} (s : (subsetSimplicial E M U) _⦋n⦌) : Simplex E M n :=
  (simplexEquiv n).symm s.val

theorem ordinary_simplexOfSubset {U : Set M} {n : ℕ} (s : (subsetSimplicial E M U) _⦋n⦌) :
    ordinary (simplexOfSubset s)=s.val.val :=
  congrArg Subtype.val ((simplexEquiv n).apply_symm_apply s.val)

theorem simplexOfSubset_mem {U : Set M} {n : ℕ} (s : (subsetSimplicial E M U) _⦋n⦌)
    (x : SimplexCurrents.simplex n) : (simplexOfSubset s).val x ∈ U := by
  have h := (mem_inSubset_iff U _ s.val).mp s.property (ULift.up (SimplexCurrents.toStandard n x))
  rw [← ordinary_simplexOfSubset s] at h
  change (simplexOfSubset s).val (SimplexCurrents.fromStandard n (SimplexCurrents.toStandard n x)) ∈ U at h
  simpa only [SimplexCurrents.fromStandard_toStandard] using h

def toSubset {U : Set M} {n : ℕ} (σ : Simplex E M n) (hσ : ∀ x,σ.val x ∈ U) :
    (subsetSimplicial E M U) _⦋n⦌ :=
  ⟨toSimplicial σ,(mem_inSubset_iff U _ _).mpr (fun x ↦ hσ (SimplexCurrents.fromStandard n x.down))⟩

theorem simplexOfSubset_toSubset {U : Set M} {n : ℕ} (σ : Simplex E M n) (hσ : ∀ x,σ.val x ∈ U) :
    simplexOfSubset (toSubset σ hσ)=σ := (simplexEquiv n).symm_apply_apply σ

theorem subset_ext {U : Set M} {n : ℕ} {s t : (subsetSimplicial E M U) _⦋n⦌}
    (h : s.val.val=t.val.val) : s=t := Subtype.ext (Subtype.ext h)

def ordinarySubsetMap (U : Set M) : subsetSimplicial E M U ⟶ (SmallSingular.inSubset M U : SSet) :=
  (SmallSingular.inSubset M U).fromPreimage (subcomplex E M).ι

end ANNS.SmoothSingular

module

public import ANNS.ChapterIII.SliceGeneration
public import Oka.SolvedRelations

/-! # ANNS III.1.35–36. Sections, finite free morphisms and the sheaf of relations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Oka.Transfer (cols Equation rst)

/-- The map defined by the columns of a tuple, on the slice of opens of U. -/
def columns (M : SheafOfModules.{0} R) (s : I → Sec M U) :
    SheafOfModules.free (R := R.over U) I ⟶ M.over U :=
  (M.over U).freeHomEquiv.symm (fun l ↦ sectionOver M U (s l))

theorem columns_apply (s : I → Sec M U) (D : Over U) (i : I) :
    (columns M s).val.app (op D) (freeBasisSection (R.over U) D i) =
      (show Sec M D.left from rst M D.hom.le (s i)) := by
  exact congrArg (fun z : (M.over U).sections ↦ z.val (op D))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (fun l ↦ sectionOver M U (s l)) i)

theorem cols_columns (s : I → Sec M U) :
    cols M U (columns M s) = s := by
  funext i
  exact (columns_apply s (sliceTop U) i).trans (Oka.Transfer.rst_id M _)

theorem columns_cols (φ : SheafOfModules.free (R := R.over U) I ⟶ M.over U) :
    columns M (cols M U φ) = φ := by
  apply (M.over U).freeHomEquiv.injective
  rw [columns,Equiv.apply_symm_apply]
  funext i
  rw [SheafOfModules.freeHomEquiv_apply]
  apply Subtype.ext
  funext D
  exact Oka.Transfer.cols_eq M U φ D.unop i

def tupleEquiv (M : SheafOfModules.{0} R) (U : Opens X) (I : Type) :
    (I → Sec M U) ≃ (SheafOfModules.free (R := R.over U) I ⟶ M.over U) where
  toFun := columns M
  invFun := cols M U
  left_inv := cols_columns
  right_inv := columns_cols

/-- The sheaf of relations on the topological space U, formed from the
kernel in the slice site by mathlib's equivalence of module categories. -/
abbrev Relations (M : SheafOfModules.{0} R) (s : I → Sec M U) :
    SheafOfModules.{0} (Slice.ring R U) :=
  (Slice.realize R U).obj (kernel (columns M s))

/-- The same kernel computed after restriction to the open subspace. -/
def relationKernel (s : I → Sec M U) :
    Relations M s ≅ kernel ((Slice.realize R U).map (columns M s)) :=
  PreservesKernel.iso _ _

variable [Fintype I] [DecidableEq I]

theorem linear_combination (s : I → Sec M U) (D : Over U) (a : I → Coeff R D.left) :
    (columns M s).val.app (op D) (freeVector (R.over U) D a) =
      (show Sec M D.left from ∑ i, a i • rst M D.hom.le (s i)) := by
  rw [freeHom_apply]
  simp only [freeCoordinate_vector]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  exact congrArg (fun t : Sec M D.left ↦ a i • t) (columns_apply s D i)

/-- Concrete realization of the sections of the kernel, cf. p.384. -/
def relationSections (s : I → Sec M U) (D : Over U) :
    ↥((kernel (columns M s)).val.obj (op D)) ≃
      {a : I → Coeff R D.left // Equation M s D.hom.le a} := by
  let f := columns M s
  let coord := fun t i ↦ freeCoordinate (R.over U) D i (kernelInclusion f D t)
  have hz (t) : Equation M s D.hom.le (coord t) := by
    have h := (Oka.Transfer.kernel_eq M U f D _).mp (kernelInclusion_condition f D t)
    rw [show cols M U f = s from cols_columns _] at h
    exact h
  refine Equiv.ofBijective (fun t ↦ ⟨coord t,hz t⟩) ⟨?_,?_⟩
  · intro y z e
    apply kernelInclusion_injective f D
    apply free_section_ext
    exact fun i ↦ congrFun (congrArg Subtype.val e) i
  · rintro ⟨a,ha⟩
    obtain ⟨t,ht⟩ := exists_kernelSection f D (freeVector (R.over U) D a)
      ((linear_combination s D a).trans ha)
    refine ⟨t,Subtype.ext (funext fun i ↦ ?_)⟩
    change freeCoordinate (R.over U) D i (kernelInclusion f D t) = a i
    rw [ht,freeCoordinate_vector]

end ANNS.ChapterIII.Coherence

module

public import ANNS.ChapterII.TensorStalkCriterion
public import ANNS.ChapterII.RingedTruncation

/-! # ANNS II.3.103–105. Finite projections as sums of coordinate projections, in arbitrary rank. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkBasis

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}
open TensorStalk
open Twist SheafOfModules
open scoped Classical
variable {I : Type u} (e : M.over U ≅ localFree U I) (hx : x ∈ U)

def proj (U : Opens X) (i : I) : localFree U I ⟶ unit (ringAt X U) :=
  Sigma.desc (fun j ↦ if j = i then 𝟙 _ else 0)

theorem entry (i j : I) : ιFree j ≫ proj U i =
    if j = i then 𝟙 _ else 0 := by
  unfold proj
  erw [Sigma.ι_comp_desc]

theorem cut_eq (s : Finset I) :
    cut U s = ∑ i ∈ s, proj U i ≫ ιFree i := by
  apply Sigma.hom_ext
  intro j
  change ιFree j ≫ cut U s = ιFree j ≫ _
  rw [Preadditive.comp_sum]
  by_cases h : j ∈ s
  · rw [gen_cut j h,Finset.sum_eq_single_of_mem j h]
    · rw [← Category.assoc,entry,ite_eq_left rfl,Category.id_comp]
    · intro i _ hi
      rw [← Category.assoc,entry,ite_eq_right (Ne.symm hi),zero_comp]
  · unfold cut project
    rw [← Category.assoc]
    erw [Sigma.ι_comp_desc,dite_eq_right h,zero_comp]
    exact (Finset.sum_eq_zero fun i hi ↦ by
      rw [← Category.assoc,entry,ite_eq_right (show j ≠ i from fun he ↦ h (he.symm ▸ hi)),zero_comp]).symm

def row (i : I) : M.over U ⟶ unit (ringAt X U) := e.hom ≫ proj U i

def column (i : I) : unit (ringAt X U) ⟶ M.over U := ιFree i ≫ e.inv

theorem row_column (i j : I) : column e j ≫ row e i =
    if j = i then 𝟙 _ else 0 := by
  rw [column,row,Category.assoc,Iso.inv_hom_id_assoc,entry]

theorem trim_map (s : Finset I) :
    e.hom ≫ cut U s ≫ e.inv = ∑ i ∈ s, row e i ≫ column e i := by
  rw [cut_eq,Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by simp only [row,column,Category.assoc])

end ANNS.ChapterII.Ringed.StalkBasis

module

public import ANNS.ChapterI.CechDeRhamZigzag

/-! # The all-degree comparison extends the established degree-one map

The two maps agree on every class, including their minus sign on local
primitives. Local primitives and the constant cocycle are constructed
using the proved good-cover column exactness; they are not extra inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : ι → Opens E)
    (hU : ∀ m (t : Fin (m+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))

theorem deRhamCech_degreeOne_eq (x : OpenDeRham.Cohomology (F := F) (ambient U) 1) :
    constantFirstCohomologyEquiv (F := F) U (deRhamCechEquiv U hU 1 x)=
      firstCohomologyGoodCoverEquiv (F := F) U (intersection_preconnected_of_contractible U (hU 1)) (hU 0) x := by
  obtain ⟨a,rfl⟩ := OpenDeRham.classOf_surjective (ambient U) 1 x
  have ha : differential U 1 0 (augmentation U 1 a.val)=0 := by
    rw [augmentation_d,show OpenEuclideanForms.d (ambient U) a.val=0 from a.property,map_zero]
  obtain ⟨u,hu⟩ := column_primitive U 0 (hU 0) 0 (augmentation U 1 a.val) ha
  have hd : differential U 0 1 (-coboundary U 0 0 u)=0 := by
    rw [map_neg,differential_coboundary,hu,augmentation_closed,neg_zero]
  let z := columnZeroEquiv U 1 (intersection_preconnected_of_contractible U (hU 1))
    ⟨-coboundary U 0 0 u,hd⟩
  have hz : constantCochain U 1 z= -coboundary U 0 0 u :=
    congrArg Subtype.val ((columnZeroEquiv U 1 (intersection_preconnected_of_contractible U (hU 1))).symm_apply_apply
      ⟨-coboundary U 0 0 u,hd⟩)
  have hdz : constantCoboundary U 1 z=0 := by
    apply constantCochain_injective U 2
    rw [map_zero,constantCochain_coboundary,hz,map_neg]
    have H : coboundary U 0 1 (coboundary U 0 0 u)=0 :=
      LinearMap.congr_fun (coboundary_square U 0 0) u
    rw [H,neg_zero]
  rw [deRhamCech_degreeOne_primitives U hU a u hu ⟨z,hdz⟩ hz]
  exact (firstCohomologyComparison_local_primitives U
    (intersection_preconnected_of_contractible U (hU 1)) (hU 0)
    (intersection_preconnected_of_contractible U (hU 0)) a u hu ⟨z,hdz⟩ hz).symm

end ANNS.CechDeRham

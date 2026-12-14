module

public import ANNS.ChapterI.MVAugmentation

/-! # Connected intersection and singular H₁ for two contractible opens
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

open SmallSingular ANNS.AlgebraicTopology
variable (X : Type u) [TopologicalSpace X] (U V : Set X)


theorem subset_augmentation [PathConnectedSpace U] :
    IsIso ((inSubset X U : SSet).homology₀ε coeff) := by
  let e := homologyMapIso (((SSet.chainComplexFunctor _).obj coeff).mapIso (subsetIso X U)) 0
  have he : e.hom ≫ (inSubset X U : SSet).homology₀ε coeff =
      (singular U).homology₀ε coeff := augmentation_natural coeff (subsetIso X U).hom
  have hs : IsIso ((singular U).homology₀ε coeff) :=
    inferInstanceAs (IsIso ((TopCat.of U).singularHomology₀ε coeff))
  rw [← he] at hs
  exact (isIso_comp_left_iff e.hom _).mp hs

theorem overlap_mono [PathConnectedSpace ↥(U ∩ V)] :
    Mono (homologyMap (fstIn coeff (inSubset X U) (inSubset X V)) 0) := by
  have hi : IsIso (((inSubset X U ⊓ inSubset X V : (singular X).Subcomplex) : SSet).homology₀ε coeff) := by
    rw [← inSubset_inter]
    exact subset_augmentation X (U ∩ V)
  exact mono_of_mono_fac (augmentation_natural coeff
    (SSet.Subcomplex.homOfLE (inf_le_left : inSubset X U ⊓ inSubset X V ≤ inSubset X U)))

theorem one_zero (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] [PathConnectedSpace ↥(U ∩ V)] :
    IsZero (IntegralSingularHomology X 1) :=
  (homology_one_zero coeff (inSubset X U) (inSubset X V)
    ((integralSingularHomology_isZero_of_contractible U 1 one_ne_zero).of_iso (localIso X U 1))
    ((integralSingularHomology_isZero_of_contractible V 1 one_ne_zero).of_iso (localIso X V 1))
    (overlap_mono X U V)).of_iso (unionIso X U V hu hv hc 1).symm

end ANNS.MayerVietoris

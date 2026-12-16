module

public import ANNS.ChapterII.FlatChernKernel
public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS II.3.86–88. Appendix pp.878–879 via the ordinary integral evaluation map, also on disconnected locally contractible spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}


variable (hX : LocallyContractibleSpace X)

include hX in
theorem sheaf_injective_of_singular {G F : Type} [AddCommGroup G] [AddCommGroup F]
    (f : G →ₗ[ℤ] F) (m : ℕ) (h : Function.Injective
      (Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X) f m)) :
    Function.Injective (Sheaf.H.map (coefficient X f) m) := by
  intro a b he
  apply (SingularEdge.sheaf hX G m).injective
  apply h
  rw [← SingularEdge.sheaf_natural,← SingularEdge.sheaf_natural,he]

variable [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]
include hX in
theorem mini_exercise_3_88_i_lc :
    Function.Injective (Sheaf.H.map.{0} (coefficient X (fromInteger ℂ 1)) 2) :=
  sheaf_injective_of_singular hX _ 2 (mini_exercise_3_88_i_singular X)

include hX in
theorem localExp_lift (y : Hs (GX X UnitGroup) 1) :
    ∃ z : Hs (GX X ℂ) 1, Sheaf.H.map (localExp X).g 1 z = y := by
  apply connectingS_kernel (localExp_exact X)
  apply mini_exercise_3_88_i_lc hX
  exact (connecting_composite y).trans (map_zero _).symm

include hX in
theorem exponential_diagram_lc (y : Hs (GX X UnitGroup) 1) :
    Sheaf.H.map (lcToContinuous X UnitGroup) 1 y = 0 := by
  apply (deltaExp X 0).injective
  rw [map_zero,exp_naturality]
  obtain ⟨z,rfl⟩ := localExp_lift hX y
  exact connectingS_zero (localExp_exact X) z

include hX in
theorem mini_exercise_3_88_ii_lc (P : CousinData.Flat.Presented X ℂˣ ℂ) :
    P.space.atlas.Isomorphic (Transition.productAtlas X) :=
  flat_product_of_injective (mini_exercise_3_88_i_lc hX) P

end ANNS.ChapterII.ContinuousAtlas

module

public import ANNS.ChapterII.PointFiberSplit
public import ANNS.ChapterII.FramePullbackRank

/-! # ANNS II.3.98, II.3.107, II.3.110. The complex dimension of the fiber is the rank, also for locally varying rank. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S : LocRingSpC} (y : S.space) {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)

theorem dimension_chart {U : Opens S.space} {I : Type} [Fintype I]
    (e : InternalHom.Chart M U I) (h : y ∈ U) :
    Module.finrank ℂ (fiber S y M) = Fintype.card I :=
  (coordinates (ofPoint y) e h).finrank_eq.trans (Module.finrank_pi ℂ)

theorem dimension (hm : FiniteLocallyFree M) :
    Module.finrank ℂ (fiber S y M) = Twist.rank hm y := by
  obtain ⟨U,hu,⟨e⟩⟩ := exists_frame hm y
  rw [dimension_chart y e.toChart hu,Fintype.card_ulift,Fintype.card_fin]

theorem finite_fiber (hm : FiniteLocallyFree M) :
    FiniteDimensional ℂ (fiber S y M) := by
  obtain ⟨U,hu,r,⟨e⟩⟩ := locally_trivial hm y
  exact Module.Finite.of_surjective (coordinates (ofPoint y) e.toChart hu).symm.toLinearMap
    (coordinates (ofPoint y) e.toChart hu).symm.surjective

theorem locally_constant (hm : FiniteLocallyFree M) :
    IsLocallyConstant (fun y : S.space ↦ Module.finrank ℂ (fiber S y M)) := by
  simp_rw [fun y ↦ dimension (S := S) y hm]
  exact Twist.rank_locally_constant hm

end ANNS.ChapterII.Ringed.PointFiber

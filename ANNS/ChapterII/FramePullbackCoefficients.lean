module

public import ANNS.ChapterII.FramePullbackBasis

/-! # ANNS II.3.99, II.3.103–104. Coordinates of the pulled back section and the actual map of structure sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

abbrev ringMap (T : Opens Y) : R Y T →+* R X (preimage f T) :=
  (f.hom.c.app (op T)).hom

theorem ringMap_res (h : T ≤ U) (a : R Y U) :
    ringMap f T (resR h a) = resR (le f h) (ringMap f U a) :=
  ConcreteCategory.congr_hom (f.hom.c.naturality (homOfLE h).op) a

theorem pullSection_smul (a : R Y U) (v : sec M U) :
    pullSection f M U (a • v) = ringMap f U a • pullSection f M U v :=
  map_smul (((proposition_3_99_ii f).unit.app M).val.app (op U)).hom a v

theorem pullSection_sum (v : I → sec M U) :
    pullSection f M U (∑ i, v i) = ∑ i, pullSection f M U (v i) :=
  map_sum (((proposition_3_99_ii f).unit.app M).val.app (op U)).hom _ _

variable (e : InternalHom.Chart M U I)

theorem pull_expansion (k : T ≤ U) (a : sec M T) :
    ∑ i, ringMap f T (e.coord k a i) • (chart f e).basis (le f k) i =
      pullSection f M T a := by
  have he := congrArg (pullSection f M T) (e.expansion k a)
  rw [pullSection_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  rw [pullSection_smul,basis_preimage]

theorem coord (k : T ≤ U) (a : sec M T) :
    (chart f e).coord (le f k) (pullSection f M T a) = ringMap f T ∘ e.coord k a := by
  rw [← pull_expansion f e k a,map_sum]
  funext j
  simp [Finset.sum_apply,InternalHom.Chart.coord_basis]

end ANNS.ChapterII.Ringed.FramePullback

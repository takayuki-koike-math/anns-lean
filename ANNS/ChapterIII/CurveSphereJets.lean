module

public import ANNS.ChapterIII.CurveSphereSections

/-! # ANNS v1.2 p.517, III.2.178. Length-two evaluation in genus zero -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]

open Principal HolBundle HolBundle.Presentation KodairaEmbedding
open ANNS.Projective
open scoped LinearAlgebra.Projectivization


open Cartier Cartier.Twist

variable (L : HolBundle.Object A 1) (hg : genus A = 0)
    (he : algebraicDegree b (Line.cl L) = 1)

include he hg in
theorem vanish_two (x y : X) : H1Zero ((atTwo b x y).tensorWith L.sheaf) := by
  have hJ : Modules.Invertible (atTwo b x y).asModule := ideal_rank _
  have hL : Modules.Invertible (show Mod A.object from L.sheaf) := L.rank
  apply vanish_negative_one b (Framing.invertible_tensor hJ hL) hg
  erw [Framing.remark_3_104_tensor hJ hL,map_add,double_value]
  change -2 + algebraicDegree b (Line.cl L) = -1
  omega

include b he hg in
theorem one_very_ample : VeryAmple L := by
  apply veryAmple_of_interpolation
  constructor
  · intro x y U T hne e f hx hy
    refine formula_191_pair (atTwo b x y) L hne e f hx hy (double_support b x y) ?_ ?_
      (vanish_two b L hg he x y)
    · rw [atTwo_stalk,A.pointIdeal_stalk_off hne,A.pointIdeal_stalk]
      simp [maximal]
    rw [atTwo_stalk,A.pointIdeal_stalk_off hne.symm,A.pointIdeal_stalk]
    simp [maximal]
  · intro x T e hx
    refine formula_191_jet (atTwo b x x) L e hx ?_ ?_ (vanish_two b L hg he x x)
    · simpa using double_support b x x
    rw [atTwo_stalk,A.pointIdeal_stalk,pow_two]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

module

public import ANNS.ChapterI.FlatAlongComposition
public import ANNS.ChapterI.FlatMapSection
public import ANNS.ChapterII.LocalDRFlat

/-! # ANNS II.3.65, II.3.73, II.3.83. The identity, inverse and composite of changes of parallel frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}


def identity (hc : c.IsFlat) : Along c c id where
  val _ := 1
  parallel i j x hi hj := by
    have h (y : M) (hi' : y ∈ c.U i) (hj' : y ∈ c.U j) :
        change c c id (fun _ ↦ 1) i j y = c.transition j i y := by
      unfold change
      rw [mul_one]
      exact c.cocycle _ _ _ _ hj' (c.cover y).choose_spec hi'
    rw [h x hi hj]
    filter_upwards [(c.isOpen_U i).eventually_mem hi,(c.isOpen_U j).eventually_mem hj,
      transition_constant c hc j i hj hi] with y hy hz he
    exact (h y hy hz).trans he

def backward (P : Along c d id) : Along d c id :=
  reverse P (s := id) (fun _ ↦ rfl) continuous_id

theorem backward_val (P : Along c d id) (x : M) :
    (backward P).val x = (P.val x)⁻¹ := rfl

theorem backward_twice (P : Along c d id) : backward (backward P) = P :=
  Along.eq_of_val fun _ ↦ inv_inv _

theorem comp_backward (P : Along c d id) (hc : c.IsFlat) :
    P.comp (backward P) continuous_id = identity hc :=
  Along.eq_of_val fun _ ↦ inv_mul_cancel _

theorem backward_comp (P : Along c d id) (hd : d.IsFlat) :
    (backward P).comp P continuous_id = identity hd :=
  Along.eq_of_val fun _ ↦ mul_inv_cancel _

end ANNS.ChapterII.LocalDeRham.Change

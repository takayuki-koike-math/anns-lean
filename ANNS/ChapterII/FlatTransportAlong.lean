module

public import ANNS.ChapterII.FlatTransportCharts

/-! # ANNS II.3.65, II.3.73, II.3.83. Existence and uniqueness of parallel transport specified on a common refinement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules FlatMaps
open Filter Topology
open scoped ContDiff Manifold

variable {J L R B : Type} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B} {f : N → M}

namespace Charts

variable (T : Charts c d f R) (hc : c.IsFlat) (hd : d.IsFlat) (hf : Continuous f)

def along : Along c d f where
  val := T.fiber
  parallel i j y hi hj := by
    obtain ⟨a,ha⟩ := T.covers y
    rw [T.relative i j a ha hi hj]
    filter_upwards [(T.V a).isOpen.eventually_mem ha,(hf.tendsto y).eventually
      ((c.isOpen_U i).eventually_mem hi),(d.isOpen_U j).eventually_mem hj,
      T.locally a y ha,transition_constant d hd j (T.target a) hj (T.right a y ha),
      (hf.tendsto y).eventually (transition_constant c hc (T.source a) i
        (T.left a y ha) hi)] with z h h₁ h₂ h₃ h₄ h₅
    rw [T.relative i j a h h₁ h₂,h₃,h₄,h₅]

theorem along_matrix (a : R) {y : N} (ha : y ∈ T.V a) :
    change c d f (T.along hc hd hf).val (T.source a) (T.target a) y = T.matrix a y := by
  change change c d f T.fiber _ _ _ = _
  rw [T.relative _ _ a ha (T.left a y ha) (T.right a y ha),
    d.transition_self _ (T.right a y ha),c.transition_self _ (T.left a y ha),
    one_mul,mul_one]

theorem unique (P : Along c d f)
    (h : ∀ a, ∀ y ∈ T.V a,
      change c d f P.val (T.source a) (T.target a) y = T.matrix a y) :
    P = T.along hc hd hf := by
  apply Along.eq_of_val
  intro y
  obtain ⟨a,ha⟩ := T.covers y
  exact mul_left_cancel (mul_right_cancel ((h a y ha).trans (T.along_matrix hc hd hf a ha).symm))

end Charts

end ANNS.ChapterII.LocalDeRham.Change

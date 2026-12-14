module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Covering.Basic

/-! # Continuous Cousin data and their bundles, ANNS I.7.26–28

Transitions use ANNS's convention: f(i,j) changes j-coordinates into
i-coordinates. Off-overlap values are harmless extensions of the maps;
every axiom and every use of a transition has explicit overlap hypotheses.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle

namespace ANNS.CousinData

structure Cocycle (ι X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G] where
  U : ι → Set X
  isOpen_U : ∀ i,IsOpen (U i)
  cover : ∀ x,∃ i,x ∈ U i
  transition : ι → ι → X → G
  continuousOn_transition : ∀ i j,ContinuousOn (transition i j) (U i ∩ U j)
  cocycle : ∀ i j k x,x ∈ U i → x ∈ U j → x ∈ U k →
    transition i j x * transition j k x = transition i k x

namespace Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G)

theorem transition_self (i : ι) {x : X} (hx : x ∈ c.U i) : c.transition i i x = 1 := by
  have h := c.cocycle i i i x hx hx hx
  exact mul_right_cancel (by simpa only [one_mul] using h)

theorem transition_inverse (i j : ι) {x : X} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    c.transition j i x = (c.transition i j x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [c.cocycle j i j x hj hi hj,c.transition_self j hj]

variable [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def core : FiberBundleCore ι X F where
  baseSet := c.U
  isOpen_baseSet := c.isOpen_U
  indexAt x := (c.cover x).choose
  mem_baseSet_at x := (c.cover x).choose_spec
  coordChange i j x v := c.transition j i x • v
  coordChange_self i x hx v := by rw [c.transition_self i hx,one_smul]
  continuousOn_coordChange i j := by
    have hc : ContinuousOn (fun p : X × F ↦ c.transition j i p.1)
        ((c.U i ∩ c.U j) ×ˢ univ) :=
      (c.continuousOn_transition j i).comp continuous_fst.continuousOn
        (fun _ hp ↦ ⟨hp.1.2,hp.1.1⟩)
    exact hc.smul continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_smul,c.cocycle k j i x hx.2 hx.1.2 hx.1.1]

abbrev TotalSpace := (c.core (F := F)).TotalSpace

abbrev projection : c.TotalSpace (F := F) → X := (c.core (F := F)).proj

theorem continuous_projection : Continuous (c.projection (F := F)) :=
  (c.core (F := F)).continuous_proj

theorem projection_surjective [Nonempty F] : Function.Surjective (c.projection (F := F)) :=
  fun x ↦ ⟨⟨x,Classical.arbitrary F⟩,rfl⟩

def localTrivialization (i : ι) : Trivialization F (c.projection (F := F)) :=
  (c.core (F := F)).localTriv i

theorem localTrivialization_baseSet (i : ι) : (c.localTrivialization (F := F) i).baseSet = c.U i :=
  rfl

/-- The chosen transition is recovered by changing from chart j to chart i. -/
theorem localTrivialization_transition (i j : ι) {x : X}
    (hi : x ∈ c.U i) (hj : x ∈ c.U j) (v : F) :
    c.localTrivialization i ((c.localTrivialization j).toOpenPartialHomeomorph.symm (x,v)) =
      (x,c.transition i j x • v) := by
  change (x,c.transition i ((c.core (F := F)).indexAt x) x •
    (c.transition ((c.core (F := F)).indexAt x) j x • v)) = _
  rw [← mul_smul,c.cocycle i _ j x hi ((c.core (F := F)).mem_baseSet_at x) hj]

/-- I.7.28: a discrete-fiber bundle from Cousin data is a covering map. -/
theorem isCoveringMap_projection [DiscreteTopology F] :
    IsCoveringMap (c.projection (F := F)) :=
  FiberBundle.isCoveringMap

end Cocycle
end ANNS.CousinData

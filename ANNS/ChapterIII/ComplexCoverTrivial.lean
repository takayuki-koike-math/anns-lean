module

public import Mathlib.Topology.Homotopy.Lifting
public import ANNS.ChapterIII.ComplexCoverings
public import ANNS.ChapterIII.ProjectiveLineSimplyConnected

/-! # ANNS III.2.178. The actual projection from a connected cover of a simply connected manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace Atlas.Lift

variable {B : Atlas Y} {p : X → Y} (hp : IsCoveringMap p)

theorem trivialize [ConnectedSpace X] [SimplyConnectedSpace Y] (B : Atlas Y) :
    ∃ e : (atlas B hp.isLocalHomeomorph).Biholo B,(e.e : X → Y) = p := by
  let _ := B.locally_path_connected
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨q,⟨hq,he⟩,_⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (p x) x rfl
  have hr : Function.RightInverse q p := fun z => congrFun he z
  have hl : Function.LeftInverse q p := by
    have e : (q ∘ p) = id := hp.eq_of_comp_eq (q.continuous.comp hp.continuous)
      continuous_id (funext fun z => hr (p z)) x hq
    exact fun z => congrFun e z
  refine ⟨⟨⟨p,q,hl,hr⟩,projection B hp.isLocalHomeomorph,?_⟩,rfl⟩
  intro z
  apply Atlas.Lift.lift B hp.isLocalHomeomorph q.continuous.continuousAt
  exact (identity B z).congr (Filter.Eventually.of_forall fun y => (hr y).symm)

end Atlas.Lift

end ANNS.ChapterIII.ComplexGeometry

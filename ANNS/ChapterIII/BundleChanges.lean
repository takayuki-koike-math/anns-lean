module

public import ANNS.ChapterIII.ComplexBundles
public import ANNS.ChapterI.BundleAtlas

/-! # ANNS III.2.3(iv). Recovering changes of trivializations from I.7.26 -/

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

open Bundle Atlas

namespace BundleAtlas

variable {ι : Type} {proj : Z → X} (A : Atlas X) (B : Atlas Y)
    (t : ι → Trivialization Y proj) (c : ∀ p, ∃ i, p ∈ (t i).baseSet)

variable {G : Type} [Group G] [TopologicalSpace G] [MulAction G Y]
    (D : ANNS.CousinData.Atlas ι X Z G Y proj)

/-- The hypothesis is exactly on the local product maps, not on a chosen
complex structure on the structure group. -/
def RegularAction : Prop := ∀ i j (x : X), x ∈ (D.trivialization i).baseSet →
  x ∈ (D.trivialization j).baseSet → ∀ y : Y,
    (A.prod B).RegularAt (A.prod B) (fun w ↦ (w.1,D.transition i j w.1 • w.2)) (x,y)

theorem of_action (ha : RegularAction A B D) : Holomorphic A B D.trivialization := by
  intro i j z hz
  let u := D.trivialization i
  let v := D.trivialization j
  have he : (u z).1 = proj z := u.proj_toFun z hz.1
  have hi : (u z).1 ∈ u.baseSet := he.symm ▸ (u.mem_source.mp hz.1)
  have hj : (u z).1 ∈ v.baseSet := he.symm ▸ (v.mem_source.mp hz.2)
  apply (ha j i (u z).1 hj hi (u z).2).congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((v.open_baseSet.inter u.open_baseSet).mem_nhds ⟨hj,hi⟩)] with w hw
  exact (D.transition_formula j i w.1 hw.1 hw.2 w.2).symm

theorem of_chapter_one [T2Space Z] [SecondCountableTopology Z] (ha : RegularAction A B D) :
    ∃ C : Atlas Z, IsComplexManifold C.object ∧ C.Regular A proj ∧
      ∀ i, (∀ z ∈ (D.trivialization i).source, C.RegularAt (A.prod B) (D.trivialization i) z) ∧
        ∀ y ∈ (D.trivialization i).target,
          (A.prod B).RegularAt C (D.trivialization i).toOpenPartialHomeomorph.symm y := by
  have h := of_action A B D ha
  exact ⟨atlas A B _ D.cover h,(atlas A B _ D.cover h).manifold,projection A B _ D.cover h,
    fun i ↦ ⟨fun _ hz ↦ trivialization A B _ D.cover h i hz,
      fun _ hy ↦ trivialization_inv A B _ D.cover h i hy⟩⟩

end BundleAtlas

end ANNS.ChapterIII.ComplexGeometry

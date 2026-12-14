module

public import ANNS.ChapterI.MonoLines
public import ANNS.ChapterI.MonoQuotient
public import ANNS.ChapterI.CircleMonodromyOrbits
public import ANNS.ChapterI.CircleSuspension

/-! # I.7.29 and I.7.33 — the flat unitary bundle of a rotation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

scoped instance circle_lpc : LocallyPathConnectedSpace Circle :=
  (circleCover_covering.isQuotientMap circleCover_surjective).locallyPathConnectedSpace

theorem arcs : SimpleNeighborhoods Circle := by
  intro x
  obtain ⟨s,rfl⟩ := circleCover_surjective x
  obtain ⟨e,hs,he⟩ := circleCover_covering.isLocalHomeomorph s
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_source s hs
  let D := Metric.ball s r
  let f : D → Circle := circleCover ∘ Subtype.val
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (circleCover_covering.continuous.comp continuous_subtypeVal) ?_
      (circleCover_covering.isOpenMap.comp Metric.isOpen_ball.isOpenMap_subtypeVal)
    intro a b h
    change circleCover a.val = circleCover b.val at h
    rw [he] at h
    exact Subtype.ext (e.injOn (hsub a.property) (hsub b.property) h)
  have : ContractibleSpace D :=
    (convex_ball s r).contractibleSpace ⟨s,Metric.mem_ball_self hr⟩
  let := hf.isEmbedding.toHomeomorph.symm.contractibleSpace
  exact ⟨range f,hf.isOpen_range,⟨⟨s,Metric.mem_ball_self hr⟩,rfl⟩,
    inferInstanceAs (SimplyConnectedSpace (range f))⟩

def frames : PathAtlas (1 : Circle) Circle := localPaths 1 arcs

def rotation (θ : ℝ) : Rep (1 : Circle) Circle where
  toFun a := circleCover θ ^ winding a.unop
  map_one' := by
    have h : winding 1 = 0 := by simp [winding]
    rw [MulOpposite.unop_one,h,zpow_zero]
  map_mul' a b := by rw [MulOpposite.unop_mul,winding_mul,add_comm,zpow_add]

abbrev line (θ : ℝ) := frames.bundle (rotation θ) ℂ
abbrev datum (θ : ℝ) := frames.suspension (rotation θ)

theorem monodromy (θ : ℝ) : (line θ).monodromy 1 = rotation θ :=
  frames.monodromy_bundle _

theorem generator (θ : ℝ) :
    (line θ).monodromy 1 (MulOpposite.op (loopClass (integerLoop 1))) = circleCover θ := by
  rw [monodromy]
  change circleCover θ ^ winding (loopClass (integerLoop 1)) = _
  rw [winding_integerLoop,zpow_one]

theorem remark_7_33_flat (θ φ : ℝ) :
    (line θ).Isomorphic (line φ) ↔ circleCover θ = circleCover φ := by
  rw [Presented.iso_iff _ _ 1,conjugate_iff_eq]
  constructor
  · intro h
    rw [← generator,← generator φ,h]
  · intro h
    rw [monodromy,monodromy]
    apply MonoidHom.ext
    intro a
    change circleCover θ ^ winding a.unop = circleCover φ ^ winding a.unop
    rw [h]

end ANNS.AlgebraicTopology.CircleSuspension

module

public import ANNSUedaBridge.DirectLimitLegs
public import ANNSUedaBridge.LimitIdentification

/-! # ANNS IV.1.44. Pass a compatible family of linear homeomorphisms to locally convex limits. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Sequence
variable {A B : Sequence} (e : ∀ i,A.E i ≃L[ℂ] B.E i)

def compared (i : ℕ) : A.E i →ₗ[ℂ] B.Limit :=
  (B.leg i).comp (e i).toLinearEquiv.toLinearMap

variable (h : ∀ i j (l : i ≤ j) x,B.move i j l (e i x) = e j (A.move i j l x))

include h

theorem compared_move (i j : ℕ) (l : i ≤ j) (x : A.E i) :
    compared e j (A.move i j l x) = compared e i x := by
  change B.leg j (e j (A.move i j l x)) = _
  rw [← h]
  exact B.leg_move l _

def cofinalIso : A.Limit ≃L[ℂ] B.Limit := by
  apply A.identify (compared e) (compared_move e h)
  · intro z
    obtain ⟨i,x,rfl⟩ := B.represents z
    obtain ⟨t,rfl⟩ := (e i).surjective x
    exact ⟨i,t,rfl⟩
  · intro i x hx
    obtain ⟨j,l,hj⟩ := (B.leg_zero i (e i x)).mp hx
    rw [h] at hj
    exact ⟨j,l,(e j).injective (hj.trans (map_zero _).symm)⟩
  · exact fun i => (B.continuous i).comp (e i).continuous
  intro f hf
  apply (B.final f).mpr
  intro i
  exact ((hf i).comp (e i).symm.continuous).congr fun x =>
    congrArg (fun y => f (B.leg i y)) ((e i).apply_symm_apply x)

theorem cofinalIso_apply (i : ℕ) (x : A.E i) :
    cofinalIso e h (A.leg i x) = B.leg i (e i x) :=
  A.descend_apply (compared e) (compared_move e h) i x

end Sequence
end
end ANNS.ChapterIV.JetTopology

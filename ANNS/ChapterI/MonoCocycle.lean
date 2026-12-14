module

public import ANNS.ChapterI.MonoSimple

/-! # The flat transition cocycle built from a representation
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

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
open scoped unitInterval
variable {X ι : Type*} [TopologicalSpace X] {b x y z : X}
variable {G : Type*} [Group G] (T : PathAtlas b ι) (ρ : Rep b G)

def leg (i j : ι) (p : Paths x y) : Loop b :=
  frameChange (T.s j y) ((T.s i x).trans p)

theorem leg_trans (i j k : ι) (p : Paths x y) (q : Paths y z) :
    T.leg j k q * T.leg i j p = T.leg i k (p.trans q) := by
  unfold leg
  rw [← frame_append (T.s j y) _ q,frame_mul,trans_assoc]

theorem leg_refl (i j : ι) (x : X) : T.leg i j (Path.Homotopic.Quotient.refl x) =
    frameChange (T.s j x) (T.s i x) := by rw [leg,trans_refl]

theorem leg_same (i : ι) (γ : Path x y) (h : ∀ t,γ t ∈ T.U i) :
    T.leg i i (Path.Homotopic.Quotient.mk γ) = 1 := by
  rw [leg,T.extend i γ h,frame_refl]

theorem factors_local [LocallyPathConnectedSpace X] (i j : ι) :
    IsLocallyConstant (fun x : ↥(T.U i ∩ T.U j) ↦ ρ (frameChange (T.s i x) (T.s j x))) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h := pathComponentIn_mem_nhds (((T.opened i).inter (T.opened j)).mem_nhds x.property)
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds h] with y hy
  have hxy : JoinedIn (T.U i ∩ T.U j) x.val y.val := hy
  obtain ⟨γ,hγ⟩ := hxy
  rw [← T.extend i γ (fun t ↦ (hγ t).1),← T.extend j γ (fun t ↦ (hγ t).2),frame_append]

variable [TopologicalSpace G] [LocallyPathConnectedSpace X]

def suspension : Cocycle ι X G where
  U := T.U
  isOpen_U := T.opened
  cover := T.cover
  transition i j x := ρ (frameChange (T.s i x) (T.s j x))
  continuousOn_transition i j := continuousOn_iff_continuous_domRestrict.mpr
    (T.factors_local ρ i j).continuous
  cocycle i j k _ _ _ _ := by rw [← map_mul,frame_mul]

theorem flat : (T.suspension ρ).IsFlat := T.factors_local ρ

end ANNS.CousinData.Flat.PathAtlas

module

public import ANNS.ChapterI.FlatSimplyConnectedGauge
public import Mathlib.Topology.LocallyConstant.Basic

/-! # I.8.58. The two-sheet transition cocycle on the ambient space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

abbrev Flip := Equiv.Perm Bool

theorem flip_ext {σ τ : Flip} {b : Bool} (h : σ b=τ b) : σ=τ := by
  ext c
  by_cases he : c=b
  · rwa [he]
  have h₁ : σ c ≠ τ b := h ▸ (show σ c ≠ σ b from σ.injective.ne he)
  have h₂ := τ.injective.ne he
  revert h₁ h₂
  cases σ c <;> cases τ c <;> cases τ b <;> simp

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

/-- At a point on the overlap, compare labels as germs off the hypersurface. -/
def Matches (Y : Set X) (f g : X → Bool) (x : X) (σ : Flip) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∉ Y → f z=σ (g z)

theorem Matches.unique (hd : Dense Yᶜ) {f g : X → Bool} {x : X} {σ τ : Flip}
    (h : Matches Y f g x σ) (h' : Matches Y f g x τ) : σ=τ := by
  obtain ⟨z,⟨hz,hz'⟩,hn⟩ := mem_closure_iff_nhds.mp (hd x) _ (Filter.Eventually.and h h')
  exact flip_ext ((hz hn).symm.trans (hz' hn))

structure LabelCover (Y : Set X) where
  U : X → Set X
  openU : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  label : X → X → Bool
  dense : Dense Yᶜ
  overlap : ∀ i j x,x ∈ U i → x ∈ U j → ∃ σ, Matches Y (label i) (label j) x σ

namespace LabelCover

variable (A : LabelCover Y)

def change (i j x : X) : Flip := by
  classical
  exact if h : x ∈ A.U i ∩ A.U j then (A.overlap i j x h.1 h.2).choose else 1

theorem change_matches (i j x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    Matches Y (A.label i) (A.label j) x (A.change i j x) := by
  have hm : x ∈ A.U i ∩ A.U j := ⟨hi,hj⟩
  rw [change,dite_eq_left hm]
  exact (A.overlap i j x hi hj).choose_spec

theorem locally_constant (i j x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    ∀ᶠ z in 𝓝 x, A.change i j z=A.change i j x := by
  have h := A.change_matches i j x hi hj
  unfold Matches at h
  filter_upwards [(A.openU i).mem_nhds hi,(A.openU j).mem_nhds hj,eventually_eventually_nhds.mpr h]
    with z hzi hzj hz
  exact (A.change_matches i j z hzi hzj).unique A.dense hz

local instance : TopologicalSpace Flip := ⊥

def cocycle : CousinData.Cocycle X X Flip where
  U := A.U
  isOpen_U := A.openU
  cover x := ⟨x,A.mem x⟩
  transition := A.change
  continuousOn_transition i j x hx :=
    (continuousAt_const.congr (Filter.EventuallyEq.symm (A.locally_constant i j x hx.1 hx.2))).continuousWithinAt
  cocycle i j k x hi hj hk := by
    apply Matches.unique A.dense _ (A.change_matches i k x hi hk)
    filter_upwards [A.change_matches i j x hi hj,A.change_matches j k x hj hk] with z hz hz' h
    exact (hz h).trans (congrArg (A.change i j x) (hz' h))

end LabelCover

end ANNS.Hypersurface

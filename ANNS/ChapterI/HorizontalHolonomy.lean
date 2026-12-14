module

public import ANNS.ChapterI.HorizontalGraphLeaf
public import ANNS.ChapterI.FaithfulTransport

/-! # I.8.68. The germ of horizontal holonomy along a fixed-point leaf -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)


/-- Successive changes of the actual transverse fiber variable at the subdivision points. -/
def transverseComposite (j : ℕ → ι) (z : ℕ → X) : ℕ → F → F
  | 0 => id
  | n+1 => fun u ↦ c.transition (j (n+1)) (j n) (z (n+1)) • transverseComposite j z n u

theorem transverseComposite_eq (j : ℕ → ι) (z : ℕ → X) (n : ℕ) (u : F) :
    c.transverseComposite j z n u=c.transportProduct j z n • u := by
  induction n with
  | zero => exact (one_smul G u).symm
  | succ n ih => simp only [transverseComposite,ih,transportProduct,mul_smul]

variable [TopologicalSpace F] [FaithfulSMul G F] {x : X}

theorem horizontal_holonomy (hc : c.IsFlat) (γ : Path x x)
    (t : ℕ → unitInterval) (j : ℕ → ι) (n : ℕ)
    (h₀ : t 0=0) (h₁ : t (n+1)=1) (hj : j n=j 0) (hx : x ∈ c.U (j 0))
    (ht : ∀ k ≤ n,t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) (v : F)
    (hv : ∀ a,c.flatMonodromy (F := F) hc (j 0) hx a • v=v) :
    let g := c.flatMonodromy (F := F) hc (j 0) hx (MulOpposite.op (MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    c.transverseComposite j (fun k ↦ γ (t k)) n v=v ∧
      c.transverseComposite j (fun k ↦ γ (t k)) n =ᶠ[𝓝 v] (fun u : F ↦ g • u) := by
  let a := MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have he := c.flatMonodromy_product (F := F) hc γ t j n h₀ h₁ hj hx ht hs
  refine ⟨?_,Eventually.of_forall fun u ↦ ?_⟩
  · rw [transverseComposite_eq,← he]
    exact hv a
  · exact (c.transverseComposite_eq j _ n u).trans (congrArg (· • u) he.symm)

end ANNS.CousinData.Cocycle

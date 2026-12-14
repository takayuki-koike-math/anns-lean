module

public import ANNS.ChapterI.FixedMonodromyCoordinates

/-! # I.8.68. Recover the monodromy product without a free action -/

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


variable [FaithfulSMul G F] {x : X}

theorem faithful_product [TopologicalSpace F] [ContinuousSMul G F] [DiscreteTopology F]
    (γ : Path x x) (t : ℕ → unitInterval) (j : ℕ → ι) (n : ℕ)
    (h₀ : t 0=0) (h₁ : t (n+1)=1) (hj : j n=j 0) (hx : x ∈ c.U (j 0))
    (ht : ∀ k ≤ n,t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) :
    c.monodromyRepresentation (F := F) (j 0) hx
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        c.transportProduct j (fun k ↦ γ (t k)) n := by
  apply eq_of_smul_eq_smul (α := F)
  intro v
  let e := (c.fiberCoordinate (F := F) (j 0) hx).symm v
  let hp := c.isCoveringMap_projection (F := F)
  let Γ := hp.liftPath γ e (γ.source.trans e.property.symm)
  have he := c.monodromy_product_final γ e Γ (hp.liftPath_lifts _ _ _)
    (hp.liftPath_zero _ _ _) t j n h₀ h₁ ht hs
  rw [hj] at he
  have h := c.monodromyRepresentation_transport (j 0) hx
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) e
  have h' := h.symm.trans he
  rw [show c.fiberCoordinate (j 0) hx e=v from (c.fiberCoordinate (j 0) hx).apply_symm_apply v] at h'
  exact h'.trans (congrArg (c.transportProduct j (fun k ↦ γ (t k)) n • ·)
    ((c.fiberCoordinate (F := F) (j 0) hx).apply_symm_apply v))

omit [FaithfulSMul G F] in
theorem transportProduct_discrete (hc : c.IsFlat) (j : ℕ → ι) (z : ℕ → X) (n : ℕ) :
    discreteGroupEquiv G ((c.discrete hc).transportProduct j z n)=c.transportProduct j z n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [transportProduct,map_mul,ih,transportProduct]
    rfl

theorem flatMonodromy_product (hc : c.IsFlat) (γ : Path x x)
    (t : ℕ → unitInterval) (j : ℕ → ι) (n : ℕ)
    (h₀ : t 0=0) (h₁ : t (n+1)=1) (hj : j n=j 0) (hx : x ∈ c.U (j 0))
    (ht : ∀ k ≤ n,t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) :
    c.flatMonodromy (F := F) hc (j 0) hx (MulOpposite.op (MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
        c.transportProduct j (fun k ↦ γ (t k)) n :=
  (congrArg (discreteGroupEquiv G) ((c.discrete hc).faithful_product (F := DiscreteCopy F)
    γ t j n h₀ h₁ hj hx ht hs)).trans (c.transportProduct_discrete hc j _ n)

end ANNS.CousinData.Cocycle

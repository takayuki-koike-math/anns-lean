module

public import ANNS.ChapterI.MonoSlices

/-! # The suspension has exactly the prescribed monodromy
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

variable [TopologicalSpace G] [LocallyPathConnectedSpace X]

omit [LocallyPathConnectedSpace X] in
theorem leg_next (i j k : ι) (γ : Path x y) {r s t : I}
    (h : s ≤ t) (hs : MapsTo γ (Icc s t) (T.U j)) :
    frameChange (T.s k (γ t)) (T.s j (γ t)) * T.leg i j (slice γ r s) =
      T.leg i k (slice γ r t) := by
  have h₁ := T.leg_trans i j j (slice γ r s) (slice γ s t)
  rw [T.leg_slice _ _ h hs,one_mul,slice_trans] at h₁
  have h₂ := T.leg_trans i j k (slice γ r t) (Path.Homotopic.Quotient.refl (γ t))
  rw [T.leg_refl,trans_refl] at h₂
  rw [h₁,h₂]

theorem partial_product (γ : Path x y) (t : ℕ → I) (j : ℕ → ι) (n : ℕ)
    (ht : ∀ k < n, t k ≤ t (k+1))
    (hs : ∀ k < n,MapsTo γ (Icc (t k) (t (k+1))) (T.U (j k))) :
    (T.suspension ρ).transportProduct j (fun k ↦ γ (t k)) n =
      ρ (T.leg (j 0) (j n) (slice γ (t 0) (t n))) := by
  induction n with
  | zero => rw [slice_refl,T.leg_refl,frame_refl,map_one]; rfl
  | succ n ih =>
    rw [Cocycle.transportProduct,ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hs k (Nat.lt_succ_of_lt hk))]
    exact (map_mul ρ _ _).symm.trans (congrArg ρ
      (T.leg_next _ _ _ γ (ht n n.lt_succ_self) (hs n n.lt_succ_self)))

theorem full_product (γ : Path x y) (t : ℕ → I) (j : ℕ → ι) (n : ℕ)
    (h₀ : t 0=0) (h₁ : t (n+1)=1)
    (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (T.U (j k))) :
    (T.suspension ρ).transportProduct j (fun k ↦ γ (t k)) n =
      ρ (T.leg (j 0) (j n) (Path.Homotopic.Quotient.mk γ)) := by
  have h := T.leg_trans (j 0) (j n) (j n) (slice γ (t 0) (t n)) (slice γ (t n) (t (n+1)))
  rw [T.leg_slice _ _ (ht n le_rfl) (hs n le_rfl),one_mul,slice_trans,h₀,h₁,slice_full,
    T.leg_cast] at h
  rw [T.partial_product ρ γ t j n (fun k hk ↦ ht k hk.le) (fun k hk ↦ hs k hk.le),h₀,h]

omit [LocallyPathConnectedSpace X] in
theorem leg_loop (i : ι) (hi : b ∈ T.U i) (γ : Path b b) :
    T.leg i i (Path.Homotopic.Quotient.mk γ) = classOf γ := by
  unfold leg frameChange
  rw [T.start i hi,refl_trans]
  change MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl b)))) = _
  rw [trans_refl]

/-- Surjectivity of the monodromy construction, including its normalization at b. -/
theorem realize (F : Type*) [MulAction G F] [FaithfulSMul G F] (i : ι) (hi : b ∈ T.U i) :
    (T.suspension ρ).flatMonodromy (F := F) (T.flat ρ) i hi = ρ := by
  ext a
  obtain ⟨γ,rfl⟩ := loop_rep a
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs⟩ := subdivide (T.suspension ρ) i hi γ
  rw [loop_product _ _ F i hi γ n t j h₀ h₁ hj hj' ht hs,T.full_product ρ γ t j n h₀ h₁ ht hs,
    hj,hj',T.leg_loop i hi]

end ANNS.CousinData.Flat.PathAtlas

module

public import ANNS.ChapterI.CousinQuotient
public import ANNS.ChapterI.PathSubdivision
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Transport along a finite chart chain, ANNS I.7.30(ii)

The product is ordered with the last transition on the left. Its action is
proved to equal the endpoint of an actual lifted path in the discrete-fiber
covering. The existence of a subdivision with ANNS's extra overlap conditions
is a separate assertion, not assumed as a theorem here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle unitInterval

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (c : Cocycle ι X G)

theorem coordinate_change (i j : ι) (z : c.TotalSpace (F := F))
    (hi : c.projection z ∈ c.U i) (hj : c.projection z ∈ c.U j) :
    (c.localTrivialization i z).2 =
      c.transition i j (c.projection z) • (c.localTrivialization j z).2 := by
  have hsource : z ∈ (c.localTrivialization j).source :=
    (c.localTrivialization j).mem_source.mpr hj
  have hinv : (c.localTrivialization j).toOpenPartialHomeomorph.symm
      (c.localTrivialization j z) = z :=
    (c.localTrivialization j).toPartialEquiv.left_inv hsource
  have hfst : (c.localTrivialization j z).1 = c.projection z :=
    (c.localTrivialization j).coe_fst hsource
  have h := congrArg Prod.snd
    (c.localTrivialization_transition i j hi hj (c.localTrivialization j z).2)
  have he : (c.projection z,(c.localTrivialization j z).2) =
      c.localTrivialization j z := Prod.ext hfst.symm rfl
  rw [he,hinv] at h
  exact h

variable [DiscreteTopology F]

theorem lifted_coordinate_constant (Γ : C(I,c.TotalSpace (F := F)))
    (i : ι) {a b : I} (hab : a ≤ b)
    (hchart : ∀ s ∈ Icc a b,c.projection (Γ s) ∈ c.U i) :
    (c.localTrivialization i (Γ b)).2 = (c.localTrivialization i (Γ a)).2 := by
  have hc : ContinuousOn (fun s ↦ (c.localTrivialization i (Γ s)).2) (Icc a b) :=
    ((c.localTrivialization i).continuousOn.comp Γ.continuous.continuousOn
      (fun s hs ↦ (c.localTrivialization i).mem_source.mpr (hchart s hs))).snd
  have : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact ((IsLocallyConstant.iff_continuous _).mpr
    (continuousOn_iff_continuous_domRestrict.mp hc)).apply_eq_of_preconnectedSpace
      ⟨b,⟨hab,le_rfl⟩⟩ ⟨a,⟨le_rfl,hab⟩⟩

/-- Successive transition factors, with the ANNS multiplication order. -/
def transportProduct (j : ℕ → ι) (x : ℕ → X) : ℕ → G
  | 0 => 1
  | n+1 => c.transition (j (n+1)) (j n) (x (n+1)) * transportProduct j x n

theorem transport_endpoint (Γ : C(I,c.TotalSpace (F := F)))
    (t : ℕ → I) (j : ℕ → ι) (N : ℕ)
    (ht : ∀ k < N,t k ≤ t (k+1))
    (hseg : ∀ k < N,∀ s ∈ Icc (t k) (t (k+1)),c.projection (Γ s) ∈ c.U (j k))
    (hchart : ∀ k ≤ N,c.projection (Γ (t k)) ∈ c.U (j k)) :
    (c.localTrivialization (j N) (Γ (t N))).2 =
      c.transportProduct j (fun k ↦ c.projection (Γ (t k))) N •
        (c.localTrivialization (j 0) (Γ (t 0))).2 := by
  induction N with
  | zero => simp [transportProduct]
  | succ N ih =>
    rw [c.coordinate_change (j (N+1)) (j N) _ (hchart _ le_rfl)
      (hseg N (Nat.lt_succ_self N) _ ⟨ht N (Nat.lt_succ_self N),le_rfl⟩)]
    rw [c.lifted_coordinate_constant Γ (j N) (ht N (Nat.lt_succ_self N))
      (hseg N (Nat.lt_succ_self N))]
    rw [ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hseg k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hchart k (Nat.le_succ_of_le hk))]
    exact (mul_smul _ _ _).symm

/-- The same product computes the genuine covering-space monodromy. -/
theorem monodromy_product {x : X} (γ : Path x x)
    (e : c.projection (F := F) ⁻¹' {x}) (Γ : C(I,c.TotalSpace (F := F)))
    (hΓ : c.projection ∘ Γ = γ) (h0 : Γ 0 = e)
    (t : ℕ → I) (j : ℕ → ι) (N : ℕ) (ht0 : t 0 = 0) (htN : t N = 1)
    (ht : ∀ k < N,t k ≤ t (k+1))
    (hseg : ∀ k < N,∀ s ∈ Icc (t k) (t (k+1)),γ s ∈ c.U (j k))
    (hchart : ∀ k ≤ N,γ (t k) ∈ c.U (j k)) :
    (c.localTrivialization (j N)
      ((c.isCoveringMap_projection.monodromy (Path.Homotopic.Quotient.mk γ) e : c.projection ⁻¹' {x}) :
        c.TotalSpace (F := F))).2 =
      c.transportProduct j (fun k ↦ γ (t k)) N •
        (c.localTrivialization (j 0) (e : c.TotalSpace (F := F))).2 := by
  have hp (s : I) : c.projection (Γ s) = γ s := congrFun hΓ s
  have he := c.transport_endpoint Γ t j N ht
    (fun k hk s hs ↦ (hp s).symm ▸ hseg k hk s hs)
    (fun k hk ↦ (hp (t k)).symm ▸ hchart k hk)
  rw [c.isCoveringMap_projection.monodromy_eq_apply_one hΓ h0]
  simpa only [ht0,htN,h0,hp] using he

/-- Include the final segment, where no additional change of coordinates occurs. -/
theorem monodromy_product_final {x : X} (γ : Path x x)
    (e : c.projection (F := F) ⁻¹' {x}) (Γ : C(I,c.TotalSpace (F := F)))
    (hΓ : c.projection ∘ Γ = γ) (hzero : Γ 0 = e)
    (t : ℕ → I) (j : ℕ → ι) (N : ℕ) (ht0 : t 0 = 0) (ht1 : t (N+1) = 1)
    (ht : ∀ k ≤ N,t k ≤ t (k+1))
    (hseg : ∀ k ≤ N,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) :
    (c.localTrivialization (j N)
      ((c.isCoveringMap_projection.monodromy (Path.Homotopic.Quotient.mk γ) e) :
        c.TotalSpace (F := F))).2 =
      c.transportProduct j (fun k ↦ γ (t k)) N • (c.localTrivialization (j 0) e).2 := by
  have hp (s : I) : c.projection (Γ s) = γ s := congrFun hΓ s
  have he := c.transport_endpoint Γ t j N (fun k hk ↦ ht k hk.le)
    (fun k hk s h ↦ (hp s).symm ▸ hseg k hk.le h)
    (fun k hk ↦ (hp _).symm ▸ hseg k hk ⟨le_rfl,ht k hk⟩)
  have hlast := c.lifted_coordinate_constant Γ (j N) (ht N le_rfl)
    (fun s h ↦ (hp s).symm ▸ hseg N le_rfl h)
  rw [c.isCoveringMap_projection.monodromy_eq_apply_one hΓ hzero]
  simpa only [ht1,ht0,hzero,hp] using hlast.trans he

/-- One group element computes transport for every initial point in the fiber. -/
theorem exists_loop_multiplier {x : X} (i : ι) (hx : x ∈ c.U i) (γ : Path x x) :
    ∃ g : G,∀ e : c.projection (F := F) ⁻¹' {x},
      (c.localTrivialization i
        ((c.isCoveringMap_projection.monodromy (Path.Homotopic.Quotient.mk γ) e) :
          c.TotalSpace (F := F))).2 = g • (c.localTrivialization i e).2 := by
  obtain ⟨N,t,j,hN,ht0,ht1,ht,j0,jN,hseg,hlast⟩ :=
    ANNS.PathSubdivision.loop_subdivision c.U c.isOpen_U c.cover i hx γ
  have ht' (k : ℕ) (hk : k < N) : t k ≤ t (k+1) := (ht k hk.le).le
  have hs (k : ℕ) (hk : k ≤ N) :
      MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k)) := by
    rcases hk.eq_or_lt with rfl | hk
    · exact hlast
    · intro s hs
      exact hseg k hk ⟨hs.1,hs.2.trans (ht (k+1) hk).le⟩
  have hc (k : ℕ) (hk : k ≤ N) : γ (t k) ∈ c.U (j k) :=
    hs k hk ⟨le_rfl,(ht k hk).le⟩
  refine ⟨c.transportProduct j (fun k ↦ γ (t k)) N,?_⟩
  intro e
  let hp := c.isCoveringMap_projection (F := F)
  let Γ := hp.liftPath γ e (γ.source.trans e.property.symm)
  have hΓ : c.projection ∘ Γ = γ := hp.liftPath_lifts _ _ _
  have hzero : Γ 0 = e := hp.liftPath_zero _ _ _
  have hproj (s : I) : c.projection (Γ s) = γ s := congrFun hΓ s
  have he := c.transport_endpoint Γ t j N ht'
    (fun k hk s h ↦ (hproj s).symm ▸ hs k hk.le h)
    (fun k hk ↦ (hproj _).symm ▸ hc k hk)
  have hfinal := c.lifted_coordinate_constant Γ (j N) (ht N le_rfl).le
    (fun s h ↦ (hproj s).symm ▸ hlast h)
  have hend : (hp.monodromy (Path.Homotopic.Quotient.mk γ) e : c.TotalSpace (F := F)) =
      Γ 1 := hp.monodromy_eq_apply_one hΓ hzero
  have he' := hfinal.trans he
  simpa only [ht1,ht0,j0,jN,hzero,hproj,hend] using he'

end ANNS.CousinData.Cocycle

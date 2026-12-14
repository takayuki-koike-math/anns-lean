module

public import ANNS.ChapterI.MonoTwist

/-! # ANNS conventions and transition products for an arbitrary based loop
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

namespace ANNS.CousinData.Flat

open AlgebraicTopology
variable {X G ι κ : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G) (d : Cocycle κ X G) (hc : c.IsFlat) (hd : d.IsFlat)

abbrev Rep (x : X) (G : Type*) [Group G] := (Pi1 X x)ᵐᵒᵖ →* G

abbrev classOf {x : X} (γ : Path x x) : (Pi1 X x)ᵐᵒᵖ :=
  MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

theorem loop_rep {x : X} (a : (Pi1 X x)ᵐᵒᵖ) : ∃ γ : Path x x, classOf γ = a := by
  suffices h : ∃ γ : Path x x, Path.Homotopic.Quotient.mk γ = a.unop.unop.asHom by
    obtain ⟨γ,hγ⟩ := h
    refine ⟨γ,?_⟩
    unfold classOf
    rw [hγ]
    rfl
  generalize a.unop.unop.asHom = p
  obtain ⟨γ⟩ := p
  exact ⟨γ,rfl⟩

theorem subdivide {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x) :
    ∃ (n : ℕ) (t : ℕ → unitInterval) (j : ℕ → ι),
      t 0 = 0 ∧ t (n+1) = 1 ∧ j 0 = i ∧ j n = i ∧
      (∀ k ≤ n,t k ≤ t (k+1)) ∧
      ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k)) := by
  obtain ⟨n,t,j,_,h₀,h₁,ht,hi,hj,hs,hl⟩ :=
    PathSubdivision.loop_subdivision c.U c.isOpen_U c.cover i hi γ
  refine ⟨n,t,j,h₀,h₁,hi,hj,fun k hk ↦ (ht k hk).le,?_⟩
  intro k hk
  rcases hk.eq_or_lt with rfl | hk
  · exact hl
  · exact fun _ h ↦ hs k hk ⟨h.1,h.2.trans (ht (k+1) hk).le⟩

variable (F : Type*) [MulAction G F] [FaithfulSMul G F]

theorem loop_product {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x)
    (n : ℕ) (t : ℕ → unitInterval) (j : ℕ → ι)
    (h₀ : t 0=0) (h₁ : t (n+1)=1) (hj : j 0=i) (hj' : j n=i)
    (ht : ∀ k ≤ n,t k ≤ t (k+1))
    (hs : ∀ k ≤ n,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) :
    c.flatMonodromy (F := F) hc i hi (classOf γ) =
        c.transportProduct j (fun k ↦ γ (t k)) n := by
  subst i
  exact c.flatMonodromy_product hc γ t j n h₀ h₁ hj' hi ht hs

/-- A faithful model gives the same element of G as the regular action. -/
theorem regular {x : X} (i : ι) (hi : x ∈ c.U i) :
    c.flatMonodromy (F := F) hc i hi = c.flatMonodromy (F := G) hc i hi := by
  ext a
  obtain ⟨γ,rfl⟩ := loop_rep a
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs⟩ := subdivide c i hi γ
  exact (loop_product c hc F i hi γ n t j h₀ h₁ hj hj' ht hs).trans
    (loop_product c hc G i hi γ n t j h₀ h₁ hj hj' ht hs).symm

end ANNS.CousinData.Flat

module

public import ANNS.ChapterIII.WeierstrassCover

/-! # Locally finite coordinate balls with controlled closures

We keep the chart description of both the open set and its closure
when choosing a countable locally finite cover from the basis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Topology TopologicalSpace Metric
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Underlying ComplexTangent

variable {X : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ}

def CoordinateBall (C : X → Chart X) (U : Set X) : Prop :=
  ∃ (p : X) (r : ℝ), 0 < r ∧ closure U ⊆ (C p).e.source ∧
    (∀ x ∈ (C p).e.source, x ∈ U ↔ (C p).e x ∈ ball ((C p).e p) r) ∧
    ∀ x ∈ (C p).e.source, x ∈ closure U ↔ (C p).e x ∈ closedBall ((C p).e p) r

variable [T2Space X]

theorem coordinate_ball_at (ha : RealAtlas C n) (p : X) {S : Set X} (hs : S ∈ 𝓝 p) :
    ∃ U : Opens X, p ∈ U ∧ IsCompact (closure (U : Set X)) ∧
      closure (U : Set X) ⊆ S ∧ CoordinateBall C U := by
  let e := (C p).e
  have hp : p ∈ e.source := ha.2.1 p
  obtain ⟨r,hr,ht⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hp)) (e.tendsto_symm hp hs))
  have hin : closedBall (e p) r ⊆ e.target := fun _ hz => (ht hz).1
  let U : Opens X := ⟨e.source ∩ e ⁻¹' ball (e p) r,e.isOpen_inter_preimage isOpen_ball⟩
  let K := e.symm '' closedBall (e p) r
  have hc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hin)
  have hu : (U : Set X) ⊆ K := fun x hx =>
    ⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩
  have hk : closure (U : Set X) ⊆ K := closure_minimal hu hc.isClosed
  have hi : e.symm '' ball (e p) r ⊆ (U : Set X) := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := hin (ball_subset_closedBall hz)
    exact ⟨e.map_target hz',show e (e.symm z) ∈ ball (e p) r by rw [e.right_inv hz']; exact hz⟩
  refine ⟨U,⟨hp,mem_ball_self hr⟩,hc.of_isClosed_subset isClosed_closure hk,
    hk.trans ?_,p,r,hr,hk.trans ?_,fun _ hx => ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (ht hz).2
  · rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hin hz)
  intro x hx
  change x ∈ closure (U : Set X) ↔ e x ∈ closedBall (e p) r
  constructor
  · intro h
    obtain ⟨z,hz,hx'⟩ := hk h
    rw [← hx',e.right_inv (hin hz)]
    exact hz
  intro h
  have hb : e x ∈ closure (ball (e p) r) := by
    rw [closure_ball _ hr.ne']
    exact h
  have hm := closure_mono hi (mem_closure_image (e.continuousAt_symm (e.map_source hx)) hb)
  rw [e.left_inv hx] at hm
  exact hm

variable [SecondCountableTopology X] {O : X → Set X}

theorem coordinate_balls (ha : RealAtlas C n) (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (U : J → Set X),
      (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j, x ∈ U j) ∧ LocallyFinite U ∧
      (∀ j, IsCompact (closure (U j))) ∧ (∀ j, ∃ x ∈ U j, closure (U j) ⊆ O x) ∧
      ∀ j, CoordinateBall C (U j) := by
  let _ := real_atlas_locally_compact ha
  let L := {V : Opens X // IsCompact (closure (V : Set X)) ∧
    (∃ x ∈ V, closure (V : Set X) ⊆ O x) ∧ CoordinateBall C V}
  have basis (p : X) (D : Set X) (hd : D ∈ 𝓝 p) :
      ∃ i : L, p ∈ i.val ∧ (i.val : Set X) ⊆ D := by
    obtain ⟨V,hp,hc,hs,hb⟩ := coordinate_ball_at ha p (inter_mem hd (ho p))
    exact ⟨⟨V,hc,⟨p,hp,fun _ hy => (hs hy).2⟩,hb⟩,hp,
      fun _ hy => (hs (subset_closure hy)).1⟩
  obtain ⟨J,c,u,he,hf⟩ := Bumping.Support.basis_cover (CompactExhaustion.choice X)
    (fun i : L => i.val) basis
  refine ⟨J,c,fun j => ((u j).val : Set X),fun j => (u j).val.isOpen,?_,hf,
    fun j => (u j).property.1,fun j => (u j).property.2.1,fun j => (u j).property.2.2⟩
  intro x
  exact Opens.mem_iSup.mp (show x ∈ iSup ((fun i : L => i.val) ∘ u) by rw [he]; trivial)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

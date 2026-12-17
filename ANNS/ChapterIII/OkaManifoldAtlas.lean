module

public import ANNS.ChapterIII.OkaFunctions
public import ANNS.ChapterIII.ChartEmbedding
public import Oka.AnalyticAtlas

/-! # ANNS III.2.8. A basis of Stein pieces for the ANNS structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Oka

variable {U V W : Opens X} {S : Set X}

include A in
theorem locallyCompact : LocallyCompactSpace X := by
  constructor
  intro x N hN
  let e := (A.chart x).e
  have hx : x ∈ e.source := A.mem x
  have hb : (𝓝 x).HasBasis
      (fun s ↦ s ∈ 𝓝 (e x) ∧ IsCompact s ∧ s ⊆ e.target) (fun s ↦ e.symm '' s) := by
    rw [← e.symm_map_nhds_eq hx]
    exact ((compact_basis_nhds _).hasBasis_self_subset
      (e.open_target.mem_nhds (e.map_source hx))).map _
  obtain ⟨s,hs,ht⟩ := hb.mem_iff.mp hN
  exact ⟨_,hb.mem_of_mem hs,ht,hs.2.1.image_of_continuousOn (e.continuousOn_symm.mono hs.2.2)⟩

theorem oka_embeddings (A : Atlas X) : Grauert.LocalEmbeddings A.oka := by
  intro p
  let a := A.chart p
  let U : Opens X := ChartModel.source a
  let u (x : U) := a.e x.val
  have he : Topology.IsOpenEmbedding u := a.e.isOpenEmbedding_restrict
  refine ⟨U,A.mem p,a.dim,u,he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ ↦ rfl,fun _ ↦ hz⟩
  · intro V g hg
    refine ⟨A.ofGood (Stein.Open.up U V) (g ∘ a.e) ?_,fun _ ↦ rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    have hr : x.val ∈ a.e.source := x.property
    exact (hg x hx).comp_of_eq (good_chart (A.admits_chart p) hr)
      (congrArg a.e ((A.chart x.val).e.left_inv (A.mem _)))
  · intro x V hx b
    let W := Stein.Open.up U V
    let t : A.Ring W := b
    refine ⟨extend t ∘ a.e.symm,(good_iff (A.admits_chart p) x.property).mp
      (extend_good t ((Stein.Open.up_mem U x).mpr hx)),Eventually.of_forall fun y hy ↦ ?_⟩
    change _ = extend t (a.e.symm (a.e y.val))
    rw [a.e.left_inv (show y.val ∈ a.e.source from y.property)]
    exact (extend_eq t ⟨y.val,(Stein.Open.up_mem U y).mpr hy⟩).symm

theorem oka_atlas (A : Atlas X) : Grauert.Atlas A.oka :=
  letI := A.locallyCompact
  A.oka_embeddings.atlas

end Atlas

end ANNS.ChapterIII.ComplexGeometry

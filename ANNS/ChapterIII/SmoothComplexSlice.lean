module

public import ANNS.ChapterIII.IndependentEquations
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # ANNS III.2.7. The analytic and underlying smooth embeddings of an adapted slice -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

theorem smooth_embedding (k : h.atlas.Pure m) (l : A.Pure n) :
    letI := k.charted
    letI := l.charted
    Manifold.IsSmoothEmbedding 𝓘(ℝ,H m) 𝓘(ℝ,H n) ∞ (Subtype.val : S → X) := by
  let := k.charted
  let := l.charted
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := H (n-m)) ?_,
    Topology.IsEmbedding.subtypeVal⟩
  intro p
  obtain ⟨r,⟨a⟩⟩ := (h.pure_iff.mp k) p
  have hn : n = m+r := (l p.val).symm.trans a.dimension
  subst n
  rw [Nat.add_sub_cancel_left]
  let := k.real ∞
  let := l.real ∞
  have hs : a.chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,H m) ∞ S :=
    IsManifold.subset_maximalAtlas ((k.mem_atlas).mpr (h.admits a))
  have ht : a.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (m+r)) ∞ X :=
    IsManifold.subset_maximalAtlas ((l.mem_atlas).mpr a.admitted)
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((blocks m r).symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv a.chart a.e a.here a.mem hs ht (fun _ hv ↦ hv) ?_
  intro v hv
  have ht' : v ∈ a.chart.target := by simpa only [mfld_simps] using hv
  exact a.insert_param ht'

theorem analytic_embedding (k : h.atlas.Pure m) (l : A.Pure n) :
    letI := k.charted
    letI := l.charted
    Manifold.IsSmoothEmbedding 𝓘(ℂ,H m) 𝓘(ℂ,H n) ω (Subtype.val : S → X) := by
  let := k.charted
  let := l.charted
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := H (n-m)) ?_,
    Topology.IsEmbedding.subtypeVal⟩
  intro p
  obtain ⟨r,⟨a⟩⟩ := (h.pure_iff.mp k) p
  have hn : n = m+r := (l p.val).symm.trans a.dimension
  subst n
  rw [Nat.add_sub_cancel_left]
  let := k.complex ω
  let := l.complex ω
  have hs : a.chart ∈ IsManifold.maximalAtlas 𝓘(ℂ,H m) ω S :=
    IsManifold.subset_maximalAtlas ((k.mem_atlas).mpr (h.admits a))
  have ht : a.e ∈ IsManifold.maximalAtlas 𝓘(ℂ,H (m+r)) ω X :=
    IsManifold.subset_maximalAtlas ((l.mem_atlas).mpr a.admitted)
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((blocks m r).symm) a.chart a.e a.here a.mem hs ht (fun _ hv ↦ hv) ?_
  intro v hv
  have ht' : v ∈ a.chart.target := by simpa only [mfld_simps] using hv
  exact a.insert_param ht'

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry

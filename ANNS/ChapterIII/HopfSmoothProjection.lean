module

public import ANNS.ChapterIII.HopfSmoothPolar
public import ANNS.ChapterIII.HopfFirstBetti

/-! # ANNS III.2.129. Smoothness of the projection and the sphere–circle map in the quotient atlas -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter
open scoped ContDiff Manifold
attribute [local instance] dimension
local notation "𝕊" => (ModelWithCorners.prod (𝓡 3) (𝓡 1))

theorem local_admitted (p : P) :
    (atlas ha hb).Admits (localChart ha hb p) := by
  intro z hz
  exact ⟨transition ha hb _ _ z ((atlas ha hb).mem z) hz,
    transition ha hb _ _ z hz ((atlas ha hb).mem z)⟩

theorem cover_smooth :
    letI := (pure ha hb).charted
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H 2) ∞ (fun z : domain ↦ projection ha hb z) := by
  let := (pure ha hb).charted
  let := (pure ha hb).real ∞
  intro p
  let e : OpenPartialHomeomorph (Space ha hb) (H 2) := (localChart ha hb p).e
  have he : e ∈ _root_.atlas (H 2) (Space ha hb) :=
    ((pure ha hb).mem_atlas).mpr (local_admitted ha hb p)
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H 2) ∞ (Space ha hb) :=
    StructureGroupoid.subset_maximalAtlas _ he
  have hu : ambient p.val ∈ e.target :=
    ⟨(into p).map_source (show p ∈ (into p).source from trivial),by
      change (into p).symm ((into p) p) ∈ (slice ha hb p).source
      rw [(into p).left_inv (show p ∈ (into p).source from trivial)]
      exact strip_mem ha hb p⟩
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,H 2) ∞ (fun u : domain ↦ ambient u.val) p :=
    ((ambient.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.comp contMDiff_subtypeVal) p
  refine ((contMDiffAt_symm_of_mem_maximalAtlas hm hu).comp p hs).congr_of_eventuallyEq ?_
  filter_upwards with u
  change projection ha hb u = projection ha hb ((into p).symm ((into p) u))
  rw [(into p).left_inv (show (u:P) ∈ (into p).source from trivial)]

theorem forward_smooth :
    letI := (pure ha hb).charted
    ContMDiff 𝓘(ℝ,H 2) 𝕊 ∞ (homeo ha hb) := by
  let := (pure ha hb).charted
  intro z
  let p := rep ha hb z
  let f := slice ha hb p
  have hs : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (fun w ↦ ambient (f.symm w).val) z :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ,H 2))
  have ht : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,E) ∞ (fun w ↦ (f.symm w).val) z := by
    have hi : ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ,E) ∞ ambient.symm :=
      (ambient.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
    refine ((hi _).comp z hs).congr_of_eventuallyEq ?_
    filter_upwards with w
    exact (ambient.symm_apply_apply (f.symm w).val).symm
  have hu := (ContMDiffAt.subtypeVal_comp_iff domain (fun w ↦ f.symm w) z).mp ht
  refine (((orbit_smooth ha hb) _).comp z hu).congr_of_eventuallyEq ?_
  filter_upwards [f.open_target.mem_nhds (show z ∈ f.target from ((atlas ha hb).mem z).1)] with w hw
  exact congrArg (homeo ha hb) (f.right_inv hw).symm

end Hopf

end ANNS.ChapterIII.ProjectiveTopology

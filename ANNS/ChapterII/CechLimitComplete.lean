module

public import ANNS.ChapterII.CechLimitNeighborhoods

/-! # ANNS II.3.118. Uniform embeddings, Hausdorffness and completeness of strict Čech limits. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
attribute [local instance] reals scalarTower real_smul convex stage_group


theorem embedding (i : ℕ) : IsUniformEmbedding (P.embed i) := by
  let := Module.restrictScalars ℝ ℂ E
  have := IsScalarTower.restrictScalars ℝ ℂ E
  refine ⟨isUniformInducing_iff_uniformSpace.mpr ?_,P.injective i⟩
  apply IsUniformAddGroup.ext (IsUniformAddGroup.comap (P.embed i)) (P.stage_group i)
  rw [UniformSpace.toTopologicalSpace_comap,nhds_induced,map_zero]
  exact (P.induced_zero i).symm

include P in
theorem hausdorff : T2Space E := by
  let := Module.restrictScalars ℝ ℂ E
  have := IsScalarTower.restrictScalars ℝ ℂ E
  have : T1Space E := by
    apply t1Space_iff_specializes_imp_eq.mpr
    intro x y h
    obtain ⟨i,hi⟩ := P.cover x
    obtain ⟨j,hj⟩ := P.cover y
    obtain ⟨a,ha⟩ := P.monotone (le_max_left i j) hi
    obtain ⟨b,hb⟩ := P.monotone (le_max_right i j) hj
    have := (P.frechet (max i j)).hausdorff
    have he : P.embed (max i j) a ⤳ P.embed (max i j) b := by
      change P.embed _ a = x at ha
      change P.embed _ b = y at hb
      rwa [ha,hb]
    have e : a = b := ((P.embedding _).isEmbedding.isInducing.specializes_iff.mp he).eq
    exact ha.symm.trans (e ▸ hb)
  infer_instance

variable [Module ℝ E] [IsScalarTower ℝ ℂ E]

theorem image_complete (i : ℕ) : IsComplete (P.images i : Set E) := by
  have := (P.frechet i).complete
  exact (P.embedding i).isComplete_range

theorem image_closed (i : ℕ) : IsClosed (P.images i : Set E) := by
  have := P.hausdorff
  exact (P.image_complete i).isClosed

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
include P in
theorem complete : CompleteSpace E := by
  let := Module.restrictScalars ℝ ℂ E
  have := IsScalarTower.restrictScalars ℝ ℂ E
  have : ContinuousSMul ℝ E :=
    ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  exact StrictLF.completeSpace P.images P.monotone P.cover P.isFinal P.image_complete

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

module

public import ANNS.ChapterIII.DolbeaultLFStages

/-! # ANNS III.2.115. Strictness, completeness and bounded sets in the LF space -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.LocallyConvexFinal ANNS
variable [T2Space X]

variable (K : CompactExhaustion X)

theorem step_range (j : ℕ) :
    Set.range (C.insertStage p q K j) = (C.step p q K j : Set (C.LF p q K)) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact w.property
  · intro hv
    exact ⟨⟨v.val,hv⟩,rfl⟩

theorem step_complete (j : ℕ) : IsComplete (C.step p q K j : Set (C.LF p q K)) := by
  rw [← step_range]
  exact (C.stage_embedding p q K j).isComplete_range

theorem final : StrictLF.IsFinal (C.step p q K) := by
  intro t htadd htsmul htlc hst
  apply (LocallyConvexFinal.topologicalSpace_le_iff (C.realStage p q K) (t := t)).mpr
  rw [LocallyConvexFinal.originalTop,iSup_le_iff]
  intro j
  rw [← continuous_iff_coinduced_le]
  let : TopologicalSpace (C.LF p q K) := LocallyConvexFinal.topologicalSpace (C.realStage p q K)
  let f : C.Stage p q K j → C.step p q K j := fun v ↦ ⟨C.insertStage p q K j v,v.property⟩
  have hf : @Continuous _ _ _ (TopologicalSpace.induced Subtype.val
      (LocallyConvexFinal.topologicalSpace (C.realStage p q K))) f :=
    (C.insertStage p q K j).continuous.subtype_mk _
  exact @Continuous.comp (C.Stage p q K j) (C.step p q K j) (C.LF p q K)
    _ _ t f (C.step p q K j).subtype (hst j) hf

instance lf_complete : CompleteSpace (C.LF p q K) :=
  StrictLF.completeSpace (C.step p q K) (C.step_mono p q K)
    (C.step_cover p q K) (C.final p q K) (C.step_complete p q K)

theorem lf_bounded (B : Set (C.LF p q K)) :
    Bornology.IsVonNBounded ℝ B ↔ ∃ j, B ⊆ C.step p q K j ∧
      Bornology.IsVonNBounded ℝ ((C.step p q K j).subtype ⁻¹' B) :=
  StrictLF.bounded_iff (C.step p q K) (C.step_mono p q K)
    (C.step_cover p q K) (fun j ↦ (C.step_complete p q K j).isClosed) (C.final p q K) B

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

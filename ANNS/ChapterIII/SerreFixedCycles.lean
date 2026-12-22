module

public import ANNS.ChapterIII.SerrePolarOpen
public import ANNS.ChapterIII.DolbeaultTopologicalGroups

/-! # ANNS III.2.132. A countable cover of supported cohomology by fixed-support cycles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P) (p q : ℕ)
open ANNS.NonnegativeCohomology DolbeaultQuotient
variable [T2Space X] (L : CompactExhaustion X) (j : ℕ)

/-- Closed forms with support in the j-th term of the exhaustion. -/
def stageCycles : Submodule ℂ (C.Stage p q L j) :=
  ((C.dCompact p L q).comp (C.insertStage p q L j)).ker

theorem stageCycles_closed :
    IsClosed (stageCycles C p q L j : Set (C.Stage p q L j)) :=
  ContinuousLinearMap.isClosed_ker _

instance stageCycles_complete : CompleteSpace (stageCycles C p q L j) :=
  (stageCycles_closed C p q L j).isComplete.completeSpace_coe

instance stageCycles_group : IsUniformAddGroup (stageCycles C p q L j) :=
  (stageCycles C p q L j).toAddSubgroup.isUniformAddGroup

instance stageCycles_countable : FirstCountableTopology (stageCycles C p q L j) :=
  Topology.IsInducing.firstCountableTopology
    (f := (stageCycles C p q L j).subtype) .subtypeVal

def stageCyclesIn :
    stageCycles C p q L j →L[ℂ] cycles (delta (C.dCompact p L)) q :=
  ((C.insertStage p q L j).comp (stageCycles C p q L j).subtypeL).codRestrict _
    (fun z => z.property)

def stageClass : stageCycles C p q L j →L[ℂ] C.topDolC p q L :=
  (quotient (C.dCompact p L) (C.sqCompact p L) q).comp (stageCyclesIn C p q L j)

theorem stageClass_cover (x : C.topDolC p q L) :
    ∃ i, x ∈ range (stageClass C p q L i) := by
  obtain ⟨z,rfl⟩ := (quotient_map (C.dCompact p L) (C.sqCompact p L) q).surjective x
  obtain ⟨i,w⟩ := C.step_cover p q L z.val
  let y : C.Stage p q L i := ⟨z.val.val,w⟩
  exact ⟨i,⟨y,z.property⟩,rfl⟩

end ANNS.ChapterIII.SupportDuality

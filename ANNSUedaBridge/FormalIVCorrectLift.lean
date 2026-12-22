module

public import ANNSUedaBridge.FormalIVGermMaps

/-! # ANNS IV.2.16. Correcting one local lift by a section of the kernel -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

namespace Vanishing

theorem correct_lift (f : M ⟶ N) (a : AcyclicOn M U)
    (u : Surjective (f.val.app (op U))) (y : Coherence.Sec (rest M) U)
    (z : Coherence.Sec (loose N) U)
    (e : (restMap f).val.app (op U) y = (residue N).val.app (op U) z) :
    ∃ t : Coherence.Sec (loose M) U, (residue M).val.app (op U) t = y ∧
      (looseMap f).val.app (op U) t = z := by
  obtain ⟨s,b⟩ := lift_residue a y
  have v : (residue N).val.app (op U) ((looseMap f).val.app (op U) s - z) = 0 := by
    rw [map_sub,residue_apply,b,e,sub_self]
  obtain ⟨c,d⟩ := factor v
  obtain ⟨w,rfl⟩ := u c
  refine ⟨s - (germs M).val.app (op U) w,?_,?_⟩
  · rw [map_sub,residue_zero,sub_zero,b]
  rw [map_sub,← germs_apply,d,sub_sub_cancel]

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit

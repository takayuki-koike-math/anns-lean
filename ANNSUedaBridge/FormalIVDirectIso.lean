module

public import ANNSUedaBridge.FormalIVDirectAction

/-! # ANNS IV.2.16. Reflection of isomorphisms by the direct image -/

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

variable (D : DefiningIdeal R) {E F : Sh D.object}

theorem push_bijective (f : E ⟶ F) [IsIso ((Modules.direct D.ambient).map f)] (p : D.base) :
    Bijective (atMap (R := D.object) f p) := by
  let g : push D E ⟶ push D F := (Modules.direct D.ambient).map f
  have i : IsIso g := by unfold g; infer_instance
  constructor
  · intro z w e
    obtain ⟨z,rfl⟩ := (toLocal_bijective D E p).2 z
    obtain ⟨w,rfl⟩ := (toLocal_bijective D E p).2 w
    rw [← toLocal_map,← toLocal_map] at e
    exact congrArg (toLocal D E p) (at_injective g p.val ((toLocal_bijective D F p).1 e))
  intro z
  obtain ⟨z,rfl⟩ := (toLocal_bijective D F p).2 z
  obtain ⟨w,rfl⟩ := at_surjective g p.val z
  exact ⟨_,(toLocal_map D E p f w).symm⟩

theorem push_reflects (f : E ⟶ F) [IsIso ((Modules.direct D.ambient).map f)] : IsIso f := by
  have : Mono f := (TensorStalk.mono_iff (X := D.object.space.toRingedSpace) _).mpr
    (fun p => (push_bijective D f p).1)
  have : Epi f := (TensorStalk.epi_iff (X := D.object.space.toRingedSpace) _).mpr
    (fun p => (push_bijective D f p).2)
  exact isIso_of_mono_of_epi _

end FormalModules

end ANNS.ChapterIV.SteinLimit

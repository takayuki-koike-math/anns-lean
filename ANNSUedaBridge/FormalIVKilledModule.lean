module

public import ANNSUedaBridge.FormalIVStageComparison
public import ANNSUedaBridge.FormalModuleGlue

/-! # ANNS IV.2.16. Modules killed by a power and their reduction isomorphism -/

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

def Killed (M : Sh R) (n : ℕ) : Prop :=
  ∀ y : R.space, part ((ideal R).atPoint y) (At M y) n = ⊥

theorem Killed.sub {n : ℕ} (k : Killed N n) (f : M ⟶ N) [Mono f] :
    Killed M n := by
  intro y
  rw [eq_bot_iff]
  intro z u
  have t : atMap f y z ∈ (part ((ideal R).atPoint y) (At M y) n).map (atMap f y) := ⟨_,u,rfl⟩
  rw [Division.map_part] at t
  have l : atMap f y z ∈ part ((ideal R).atPoint y) (At N y) n :=
    (smul_mono_right _ (show (atMap f y).range ≤ ⊤ from le_top)) t
  rw [k y,Submodule.mem_bot,← map_zero (atMap f y)] at l
  exact at_injective f y l

theorem mono_sec (f : M ⟶ N) [Mono f] (U : Opens R.space) :
    Injective (f.val.app (op U)) := by
  intro s t e
  apply sec_ext (M := M) (B := U)
  intro y u
  apply at_injective f y
  rw [atGerm_map,atGerm_map,e]

theorem Killed.toStage_mono (v : Killed M n) : Mono (toStage M n) := by
  apply (TensorStalk.mono_iff (X := R.space.toRingedSpace) _).mpr
  intro y
  apply injective_iff_map_eq_zero _ |>.mpr
  intro z e
  have w : z ∈ part ((ideal R).atPoint y) (At M y) n := (toStage_zero M n y z).mp e
  rw [v y,Submodule.mem_bot] at w
  exact w

theorem Killed.toStage_iso (v : Killed M n) : IsIso (toStage M n) := by
  have := v.toStage_mono
  exact isIso_of_mono_of_epi _

theorem Killed.onto (v : Killed M n) (U : Opens R.space) :
    Bijective ((toStage M n).val.app (op U)) := by
  have := v.toStage_iso
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    ((SheafOfModules.evaluation (ComplexGeometry.structureSheaf R) (op U)).map_isIso (toStage M n))

end FormalModules

end ANNS.ChapterIV.SteinLimit

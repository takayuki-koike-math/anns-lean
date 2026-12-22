module

public import ANNSUedaBridge.FormalIVQuotientTower

/-! # ANNS IV.2.16. The induced two arrows on limits and compatibility with all projections -/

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

open Sequence

variable (T : StageSystem R)

abbrev enterLim : limit T ⟶ limit (clouds T) := limMap (enter T)
abbrev releaseLim : limit (clouds T) ⟶ limit (residual T) := limMap (release T)

theorem enter_leg (n : ℕ) :
    enterLim T ≫ leg (clouds T) n = leg T n ≫ germs (term T n) :=
  limMap_π (enter T) (op n)

theorem release_leg (n : ℕ) :
    releaseLim T ≫ leg (residual T) n = leg (clouds T) n ≫ residue (term T n) :=
  limMap_π (release T) (op n)

theorem read_enter (n : ℕ) (s : Coherence.Sec (limit T) U) :
    read (clouds T) n ((enterLim T).val.app (op U) s) =
      (germs (term T n)).val.app (op U) (read T n s) :=
  congrArg (fun f : limit T ⟶ loose (term T n) => f.val.app (op U) s) (enter_leg T n)

theorem read_release (n : ℕ) (s : Coherence.Sec (limit (clouds T)) U) :
    read (residual T) n ((releaseLim T).val.app (op U) s) =
      (residue (term T n)).val.app (op U) (read (clouds T) n s) :=
  congrArg (fun f : limit (clouds T) ⟶ rest (term T n) => f.val.app (op U) s) (release_leg T n)

theorem enterLim_zero : enterLim T ≫ releaseLim T = 0 := by
  apply limit.hom_ext
  intro i
  change (enterLim T ≫ releaseLim T) ≫ leg (residual T) i.unop = _
  rw [Category.assoc,release_leg,← Category.assoc,enter_leg,Category.assoc]
  have e : germs (term T i.unop) ≫ residue (term T i.unop) = 0 :=
    cokernel.condition (germs (term T i.unop))
  rw [e,comp_zero,zero_comp]

abbrev limitRow : ShortComplex (Sh R) :=
  ShortComplex.mk (enterLim T) (releaseLim T) (enterLim_zero T)

theorem enterLim_mono : Mono (enterLim T) := by
  constructor
  intro L f g e
  apply limit.hom_ext
  intro i
  have : Mono (germs (term T i.unop)) := (triple_exact (term T i.unop)).mono_f
  apply (cancel_mono (germs (term T i.unop))).mp
  change (f ≫ leg T i.unop) ≫ _ = (g ≫ leg T i.unop) ≫ _
  rw [Category.assoc,Category.assoc,← enter_leg,← Category.assoc,← Category.assoc,e]

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit

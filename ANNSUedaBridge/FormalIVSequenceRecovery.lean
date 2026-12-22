module

public import ANNSUedaBridge.FormalIVSequenceQuotient
public import ANNSUedaBridge.FormalIVSequenceCoherent

/-! # ANNS IV.2.16. Reconstruction of the entire system on the common space -/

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

open Division Sequence
variable {T : StageSystem R}

namespace QuotientSystem

variable (a : QuotientSystem T) (h : IsFormal R)

def recover (n : ℕ) : level (limit T) n ≅ term T n :=
  let _ := a.leg_epi h n
  Constraint.quotientIso (Powers.condition (ideal R) (limit T) n) (leg T n) (a.leg_zero h n)

theorem recover_hom (n : ℕ) :
    projection (limit T) n ≫ (a.recover h n).hom = leg T n := by
  have := a.leg_epi h n
  exact Constraint.quotientIso_hom (Powers.condition (ideal R) (limit T) n)
    (leg T n) (a.leg_zero h n)

theorem recover_naturality (d : n ≤ m) :
    transition (limit T) d ≫ (a.recover h n).hom =
      (a.recover h m).hom ≫ down T d := by
  apply (cancel_epi (projection (limit T) m)).mp
  rw [← Category.assoc,← Category.assoc,a.recover_hom,legs]
  exact (congrArg (fun f : limit T ⟶ level (limit T) n => f ≫ (a.recover h n).hom)
    (Powers.proj_down (ideal R) (limit T) d)).trans (a.recover_hom h n)

def recoverSystem : reductions (limit T) ≅ T :=
  NatIso.ofComponents (fun j => a.recover h j.unop) fun {_ _} f =>
    a.recover_naturality h f.unop.le

include a h in
theorem effective :
    Coherent (limit T) ∧ ∃ e : reductions (limit T) ≅ T,
      ∀ n, projection (limit T) n ≫ e.hom.app (op n) = leg T n :=
  ⟨a.coherent_limit h,a.recoverSystem h,a.recover_hom h⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit

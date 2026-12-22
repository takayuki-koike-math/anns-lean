module

public import ANNSUedaBridge.FormalIVStageUnit
public import ANNSUedaBridge.FormalIVPullCoherent
public import ANNSUedaBridge.FormalIVQuotientRows

/-! # ANNS IV.2.16. Identification with the direct image of the analytic reduction -/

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

abbrev imageStage (M : Sh R) (n : ℕ) : Sh R := push (thick (ideal R) n) (onStage M n)

abbrev toStage (M : Sh R) (n : ℕ) : M ⟶ imageStage M n :=
  pullUnit (thick (ideal R) n) M

instance toStage_epi (M : Sh R) (n : ℕ) : Epi (toStage M n) :=
  pullUnit_epi _ _ (support_stage R n)

theorem toStage_zero (M : Sh R) (n : ℕ) (x : R.space) (z : At M x) :
    atMap (toStage M n) x z = 0 ↔ z ∈ Powers.condition (ideal R) M n x := by
  let D := thick (ideal R) n
  have g : D.atPoint x = (ideal R).atPoint x ^ (n+1) := power_at (ideal R) (n+1) x
  have e := pullUnit_zero D M (Compact.place R n x) z
  change _ ↔ z ∈ D.atPoint x • (⊤ : Submodule (LocalRing R x) (At M x)) at e
  rw [g] at e
  exact e

def stageIso (M : Sh R) (n : ℕ) : level M n ≅ imageStage M n :=
  Constraint.quotientIso _ (toStage M n) (toStage_zero M n)

theorem stageIso_hom (M : Sh R) (n : ℕ) :
    projection M n ≫ (stageIso M n).hom = toStage M n :=
  Constraint.quotientIso_hom _ _ (toStage_zero M n)

theorem stageIso_inv (M : Sh R) (n : ℕ) :
    toStage M n ≫ (stageIso M n).inv = projection M n := by
  rw [← stageIso_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end FormalModules

end ANNS.ChapterIV.SteinLimit

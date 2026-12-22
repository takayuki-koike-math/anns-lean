module

public import ANNSUedaBridge.FormalIVLimitPoint
public import ANNS.ChapterII.FlabbyAcyclic

/-! # ANNS IV.2.16. Acyclicity for the right derived functors on an arbitrary open -/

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
abbrev Γ (R : LocRingSpC) (U : Opens R.space) :=
  SheafOfModules.evaluation.{0} (ComplexGeometry.structureSheaf R) (op U)

local instance additive (R : LocRingSpC) (U : Opens R.space) :
    (Γ R U).Additive := by
  unfold Γ SheafOfModules.evaluation
  infer_instance

abbrev Flabby (M : Sh R) := SheafModules.IsFlabby (X := TopCat.of R.space)
  (ComplexGeometry.structureSheaf R) M

abbrev ZeroAt (M : Sh R) (U : Opens R.space) (q : ℕ) :=
  IsZero ((sheafCohomology (TopCat.of R.space) (ComplexGeometry.structureSheaf R) U q).obj M)

def AcyclicOn (M : Sh R) (U : Opens R.space) : Prop :=
  ∀ q, 0 < q → ZeroAt M U q

variable {S : ShortComplex (Sh R)}

theorem by_flabby (v : Flabby M) (U : Opens R.space) : AcyclicOn M U :=
  SheafModules.flabby_acyclic (X := TopCat.of R.space) _ U v

theorem lift (e : S.ShortExact) (k : AcyclicOn S.X₁ U) :
    Surjective (S.g.val.app (op U)) :=
  (ModuleCat.epi_iff_surjective ((Γ R U).map S.g)).mp
    ((proposition_3_47_iii_zero (Γ R U) e).2.2.1.epi (k 1 Nat.one_pos))

theorem first (e : S.ShortExact) (v : AcyclicOn S.X₂ U)
    (l : Surjective (S.g.val.app (op U))) : ZeroAt S.X₁ U 1 := by
  let F := Γ R U
  have : Epi (F.map S.g) := (ModuleCat.epi_iff_surjective _).mpr l
  have z : connectingZero F e = 0 := (cancel_epi (F.map S.g)).mp
    ((proposition_3_47_iii_zero F e).2.2.1.choose.trans (comp_zero).symm)
  have y := connectingZero_epi F e v
  rw [z] at y
  exact IsZero.of_epi_zero (F.obj S.X₃) ((F.rightDerived 1).obj S.X₁)

theorem quotient (e : S.ShortExact) (k : AcyclicOn S.X₁ U)
    (v : AcyclicOn S.X₂ U) : AcyclicOn S.X₃ U :=
  fun q h => (k (q+1) (Nat.succ_pos _)).of_iso (dimensionShift (Γ R U) e v q h)

theorem higher (e : S.ShortExact) (v : AcyclicOn S.X₂ U)
    (q : ℕ) (w : ZeroAt S.X₃ U (q+1)) : ZeroAt S.X₁ U (q+2) :=
  w.of_iso (dimensionShift (Γ R U) e v _ (Nat.succ_pos q)).symm

theorem congr (f : M ≅ N) (a : AcyclicOn N U) : AcyclicOn M U :=
  fun q v => (a q v).of_iso ((sheafCohomology (TopCat.of R.space)
    (ComplexGeometry.structureSheaf R) U q).mapIso f)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit

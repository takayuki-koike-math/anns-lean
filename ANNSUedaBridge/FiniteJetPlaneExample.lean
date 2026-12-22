module

public import ANNSUedaBridge.FiniteJetStalkPreservation
public import ANNSUedaBridge.AdicPlaneCompletion

/-! # ANNS IV.2.4. A concrete failure of preservation by the stalk functor -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

open TopCat


open FormalPrinciple.Change.JetStage
open CategoryTheory.Limits TopCat.Presheaf

/-- The obstruction detected by the accumulating poles persists for the actual
map from the stalk of the sheaf limit to the limit of the stalks. -/
theorem plane_comparison : Injective (germComparison J (axis 0)) ∧
    ¬ Surjective (germComparison J (axis 0)) := by
  have e : (germComparison J (axis 0)).hom = canonical 0 :=
    RingHom.ext fun a => germComparison_apply J (axis 0) a
  change Injective (germComparison J (axis 0)).hom ∧ ¬ Surjective (germComparison J (axis 0)).hom
  rw [e]
  exact remark_2_20

theorem not_preserves_jet_limit :
    ¬ PreservesLimit (diagram J Y) (stalks (R:=R) (axis 0)) :=
  fun h => remark_2_20.2 ((preserves_iff J (axis 0)).mp h).2

def finiteGerm (n : ℕ) : (JetStage.presheaf J n Y).stalk (axis 0) :=
  evaluation J n (axis 0) missing

theorem finiteGerm_compatible {m n : ℕ} (h : m ≤ n) :
    ((stalkFunctor (X:=TopCat.of Y) CommRingCat (axis 0)).map
      (JetStage.transition J Y h).hom) (finiteGerm n) = finiteGerm m :=
  eval_transition J h (axis 0) missing

theorem all_finite_not_joint :
    (∀ n, ∃ a : Stalk 0, atStalk J n (axis 0) a = finiteGerm n) ∧
    ¬ ∃ a : Stalk 0, ∀ n, atStalk J n (axis 0) a = finiteGerm n := by
  refine ⟨fun n => projection_surjective J n (axis 0) (finiteGerm n),?_⟩
  rintro ⟨a,h⟩
  apply not_represented
  refine ⟨a,(canonical_characterization J (axis 0) a missing).mpr ?_⟩
  intro n
  rw [h]
  exact read_evaluation J n (axis 0) missing

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology

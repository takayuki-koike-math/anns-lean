module

public import ANNSUedaBridge.FormalIVLiftTower
public import ANNSUedaBridge.ClosedSteinFamily
public import ANNSUedaBridge.FormalIVSimultaneous
public import ANNSUedaBridge.FormalIVFormalSections

/-! # ANNS IV.2.16. Lifting scalar coefficients on a common Stein open set -/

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

open ClosedFormal Tower

theorem jet_of_section (D : DefiningIdeal R) (n : ℕ) (s : Ringed.Sections R.space U) :
    jet D n U (Model.restrictAnalytic D D.support U s) =
      (project (thick D n)).val.app (op U) s := by
  apply (values_iff D n U _ _).mp
  apply Subtype.ext
  funext p
  exact (values_project D n U s p).symm

theorem scalar_limit (h : IsFormal R) (s : ∀ n, sectionAt R n U)
    (e : ∀ {i j} (d : i ≤ j), (vertical R d).val.app (op U) (s j) = s i) :
    ∃ a : Ringed.Sections R.space U, ∀ n,
      (project (layer R n)).val.app (op U) a = s n := by
  obtain ⟨t,b⟩ := compose_sections (B := U) s e
  obtain ⟨a,k⟩ := (Compact.open_bijective h U).2 t
  refine ⟨a,fun n => ?_⟩
  exact (jet_of_section (ideal R) n a).symm.trans ((congrArg (jet (ideal R) n U) k).trans (b n))

theorem scalar_onto {h : IsFormal R} (s : Compact.Simultaneous h U) (n : ℕ) :
    Surjective ((thick (ideal R) n).restriction U) := by
  intro z
  obtain ⟨a,t,e⟩ := prescribe (layers R) U (vertical R) (vertical_self R)
    (vertical_comp R) (fun i => vertical_surjective (B := U) h (Nat.le_succ i) (s (i+1))) n z
  obtain ⟨b,l⟩ := scalar_limit h a e
  exact ⟨b,(l n).trans t⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit

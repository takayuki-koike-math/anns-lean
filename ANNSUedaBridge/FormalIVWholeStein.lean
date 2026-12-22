module

public import ANNSUedaBridge.FormalIVSimultaneous

/-! # ANNS IV.2.16. The underlying Stein space and its finite thickenings -/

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


open Oka.Grauert Oka.Stein Oka.AnalyticSheaf Oka.Transfer
open Intrinsic JetStage
namespace Compact

theorem full_stein_open {X : Type} [TopologicalSpace X] (A : Functions X)
    (s : IsStein A) : SteinOpen A ⊤ := by
  let P : Opens X := ⊤
  let e : P ≃ₜ X := Homeomorph.Set.univ X
  have c : Chart (onOpen A P) A e := by
    refine ⟨e.isOpenEmbedding,?_,?_⟩
    · intro V U hv t
      let i : Open.up P V ≤ U := by rintro _ ⟨x,hx,rfl⟩; exact hv hx
      exact ⟨Oka.Transfer.ρ A.R i t,fun x _ =>
        A.res i ⟨x.val.val,(Open.up_mem P x.val).mpr x.property⟩ t⟩
    · intro U t
      exact ⟨Open.up P U,t,rfl,fun _ _ => rfl⟩
  exact SteinFactor.stein_homeo c s

theorem whole {R : LocRingSpC} (h : IsFormal R) (s : SteinSpace (stage R 0)) :
    Simultaneous h ⊤ := fun n =>
  full_stein_open _ ((stein_stage h s n).oka (h.finite n))

end Compact

end ANNS.ChapterIV.SteinLimit

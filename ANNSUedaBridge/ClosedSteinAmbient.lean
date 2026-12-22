module

public import ANNSUedaBridge.ClosedSteinReadOff

/-! # ANNS IV.2.17. Lifting all equations at once -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

/-- Every compatible system on the closed space is cut out by a single
ambient section on the very same Stein neighbourhood. -/
theorem ambient_lift (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    {r : ℕ} {s : Fin r → Ringed.Sections R.space B} (g : Generators J s)
    (hs : ∀ n, SteinAt h B n) (t : Full J B) :
    ∃ f : Coherence.Sec (scalars R) B, expand J B ((project J).val.app (op B) f) = t := by
  obtain ⟨a,ha,k⟩ := lift_sequence h hj g hs t
  exact lift_of_compatible (J:=J) (B:=B) h t a ha k

theorem expand_surjective (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    {r : ℕ} {s : Fin r → Ringed.Sections R.space B} (g : Generators J s)
    (hs : ∀ n, SteinAt h B n) : Surjective (expand J B) := by
  intro t
  obtain ⟨f,hf⟩ := ambient_lift h hj g hs t
  exact ⟨(project J).val.app (op B) f,hf⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology

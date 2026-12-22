module

public import ANNSUedaBridge.ClosedSteinBasis

/-! # ANNS IV.2.17. Representing a coherent sequence by one ambient section -/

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

set_option maxHeartbeats 260000

theorem represent_sequence (h : Intrinsic.IsFormal R)
    (a : ∀ n, sectionAt R n B)
    (e : ∀ {m n} (d : m ≤ n), (vertical R d).val.app (op B) (a n) = a m) :
    ∃ f : Coherence.Sec (scalars R) B,
      ∀ n, (project (layer R n)).val.app (op B) f = a n := by
  obtain ⟨t,ht⟩ := compose_sections (B:=B) a e
  have c := (complete_iff_iso (Intrinsic.ideal R) (Intrinsic.support R)).mpr h.complete
  obtain ⟨f,rfl⟩ := (c B).2 t
  exact ⟨f,fun n => (jet_analytic (Intrinsic.ideal R) B n f).symm.trans (ht n)⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology

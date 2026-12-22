module

public import ANNSUedaBridge.FormalIVFrameLift
public import ANNSUedaBridge.FormalIVLimitPoint
public import ANNSUedaBridge.FormalIVSeparatedLevels

/-! # ANNS IV.2.16. Effectivity of compatible local sections and the forward implication -/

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

open ClosedFormal.Adic
open Division

abbrev reductions (M : Sh R) := Powers.stages (ideal R) M

theorem framed_compare {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec M U} (g : Spans M s) :
    Surjective ((compare (ideal R) M).val.app (op U)) := by
  intro t
  let z : ∀ n, Coherence.Sec (level M n) U := fun n => Sequence.read (reductions M) n t
  have w : Compatible M U z := fun {_ _} d => Sequence.read_down (reductions M) d t
  obtain ⟨f,b⟩ := frame_lift u k e g w
  refine ⟨linMap s f,Sequence.read_ext (reductions M) (U := U) ?_⟩
  intro n
  exact (congrArg (fun a : M ⟶ level M n => a.val.app (op U) (linMap s f))
    (compare_proj (ideal R) M n)).trans (b n)

theorem epi_compare (h : IsFormal R) (k : Coherent M) :
    Epi (compare (ideal R) M) := by
  apply Oka.Transfer.epi_of_lifts
  intro B t y b
  obtain ⟨A,i,a,u,e,_,s,g⟩ := frame_around h k.1 b
  obtain ⟨w,v⟩ := framed_compare u k e g (Coherence.cut (limit (reductions M)) i t)
  exact ⟨A,i,a,w,v⟩

theorem iso_compare (h : IsFormal R) (k : Coherent M) :
    IsIso (compare (ideal R) M) := by
  have := mono_compare h k.1
  have := epi_compare h k
  exact isIso_of_mono_of_epi _

theorem complete (h : IsFormal R) (k : Coherent M) : Complete (ideal R) M :=
  (complete_iff _ _).mpr (iso_compare h k)

/-- Compatible sections on any open set, with no Stein condition on that open. -/
theorem sections_unique (h : IsFormal R) (k : Coherent M)
    {z : ∀ n, Coherence.Sec (level M n) U} (w : Compatible M U z) :
    ∃! t : Coherence.Sec M U, ∀ n, (projection M n).val.app (op U) t = z n :=
  (complete h k).onOpen U z w

/-- IV.2.16(i), forward implication. The first component uses sheaves on
the finite analytic thickenings. The limit uses their direct images, identified
by stageIso with the cokernels over the formal space, compatibly with projection. -/
theorem theorem_2_16_i_forward (h : IsFormal R) (k : Coherent M) :
    (∀ n, Coherent (onStage M n)) ∧ IsIso (compare (ideal R) M) :=
  ⟨stage_coherent h k,iso_compare h k⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit

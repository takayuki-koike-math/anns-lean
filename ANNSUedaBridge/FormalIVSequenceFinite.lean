module

public import ANNSUedaBridge.FormalIVSequenceRealize

/-! # ANNS IV.2.16. Finite generation of the projective limit -/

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
variable {h : IsFormal R} (a : QuotientSystem T) {s : I → Coherence.Sec (limit T) U}

include a

theorem spans_limit (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s)) (h : IsFormal R) :
    Spans (limit T) s := by
  apply (spans s).mpr
  intro y v z
  obtain ⟨A,i,w,t,rfl⟩ := atGerm_exists (limit T) v z
  obtain ⟨B,j,b,q⟩ := Compact.simultaneous_basis h w
  let l := j.trans i
  have p : Spans (term T 0) (readRow T 0 (cutRow l s)) := by
    rw [cut_row]
    exact cut_spans l g
  obtain ⟨f,c⟩ := a.solve q (e.cut l) p (Coherence.cut (limit T) j t)
  refine ⟨coord b f,?_⟩
  change equation (l b) s (coord b f) = _
  rw [← atGerm_sum_cut]
  exact (congrArg (atGerm (limit T) b) c).trans (atGerm_cut j b t)

theorem finite_limit (h : IsFormal R) : LocallyFinitelyGenerated (limit T) := by
  intro y
  obtain ⟨V,_,b,_,e,r,s,g⟩ := a.local_frame h (U := ⊤) (x := y) trivial
  exact ⟨V,b,r,s,a.spans_limit e g h⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit

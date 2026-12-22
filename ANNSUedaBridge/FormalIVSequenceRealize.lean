module

public import ANNSUedaBridge.FormalIVSequenceAdjust

/-! # ANNS IV.2.16. Lifting a relation while retaining its prescribed jet -/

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

theorem realize (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (t : Coherence.Sec (limit T) U) (c : I → Division.Fun R U)
    (p : linMap (readRow T n s) c = read T n t) :
    ∃ f : I → Division.Fun R U, linMap s f = t ∧
      ∀ i, (thick (ideal R) n).restriction U (f i) =
        (thick (ideal R) n).restriction U (c i) := by
  obtain ⟨v,vn,b,d⟩ := a.coefficients_at u e g t c p
  choose f l using fun i => realize_coefficients h (fun m => v m i) (fun m => d m i)
  refine ⟨f,read_ext T ?_,fun i => vn ▸ l i n⟩
  intro j
  rw [read_linear]
  exact ((a.killed j).linear_eq (a := f) (b := v j) (fun i => l i j) _).trans (b j)

theorem relation (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (c : I → Division.Fun R U) (p : linMap (readRow T n s) c = 0) :
    ∃ f : I → Division.Fun R U, linMap s f = 0 ∧
      ∀ i, (thick (ideal R) n).restriction U (f i) =
        (thick (ideal R) n).restriction U (c i) :=
  a.realize u e g 0 c (n := n) (p.trans (map_zero _).symm)

theorem solve (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (t : Coherence.Sec (limit T) U) :
    ∃ f : I → Division.Fun R U, linMap s f = t := by
  obtain ⟨c,p⟩ := solve_killed u (a.coherent 0) (a.killed 0) g (read T 0 t)
  obtain ⟨f,b,_⟩ := a.realize u e g t c (n := 0) p
  exact ⟨f,b⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit

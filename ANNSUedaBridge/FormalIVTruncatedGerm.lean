module

public import ANNSUedaBridge.FormalIVSteinStages
public import ANNSUedaBridge.FormalIVInterior

/-! # ANNS IV.2.16. Commutativity of finite-stage evaluation at interior points -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic


open JetStage

theorem eval_atPoint (h : IsFormal R) (u : x ∈ interior K) (s : B R K) :
    eval x (interior_subset u) s = Tower.of _ (atPoint h u s) := by
  have e := toCompact_toOpen h (U := insideOpen K) (K := K) interior_subset (L := {x})
    (singleton_subset_iff.mpr u) s
  exact (congrArg (eval x (mem_singleton x)) e).symm

def nearProjection (h : IsFormal R) (k : IsCompact K) (n : ℕ) : B R K →+* Traces R K n :=
  (traceEquiv h k n).toRingHom.comp (truncate R K n)

theorem nearProjection_eval (h : IsFormal R) (k : IsCompact K) (n : ℕ)
    (u : x ∈ interior K) :
    (Near.ev (R := stage R n) (K := onStage R K n)
        (x := place R n x) (show x ∈ K from interior_subset u)).comp (nearProjection h k n) =
      ((thick (ideal R) n).germRestrict (place R n x)).comp (atPoint h u) := by
  apply RingHom.ext
  intro s
  change finiteStalk R n (place R n x) (Tower.level _ n (eval x (interior_subset u) s)) = _
  rw [eval_atPoint h u s]
  rfl

end Compact

end ANNS.ChapterIV.SteinLimit

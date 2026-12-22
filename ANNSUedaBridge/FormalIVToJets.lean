module

public import ANNSUedaBridge.FormalIVTraceSurjection
public import ANNSUedaBridge.FormalIVNearbyIdeal

/-! # ANNS IV.2.14. Evaluating neighbourhood representatives in any analytic thickening -/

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

namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic JetStage

def toJets (R : LocRingSpC) (K : Set R.space) (n : ℕ) :
    Sec R K →+* Compact.Stage R K n where
  toFun s := ⟨fun p => Tower.take ((ideal R).atPoint p.val.val) n (ev p.val.property s),by
    intro p
    obtain ⟨U,i,t,ht⟩ := s.property
    refine ⟨U,t,i p.val.property,?_⟩
    exact Eventually.of_forall fun y _ _ =>
      congrArg (Tower.take _ n) (ht y.val y.property)⟩
  map_zero' := Compact.stage_ext fun _ _ => map_zero (Tower.take _ n)
  map_one' := Compact.stage_ext fun _ _ => map_one (Tower.take _ n)
  map_add' _ _ := Compact.stage_ext fun _ _ => map_add (Tower.take _ n) _ _
  map_mul' _ _ := Compact.stage_ext fun _ _ => map_mul (Tower.take _ n) _ _

theorem toJets_eval (n : ℕ) (s : Sec R K) (hx : x ∈ K) :
    Compact.stageEval n x hx (toJets R K n s) =
      Tower.take ((ideal R).atPoint x) n (ev hx s) := rfl

theorem toJets_kernel (R : LocRingSpC) (K : Set R.space) (n : ℕ) :
    RingHom.ker (toJets R K n) = idealOn (thick (ideal R) n) K := by
  refine Ideal.ext fun s => ?_
  rw [RingHom.mem_ker,mem_ideal]
  constructor
  · intro e y hy
    rw [thick,power_at]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (congrArg (Compact.stageEval n y hy) e).trans (map_zero _)
  intro h
  apply Compact.stage_ext
  intro y hy
  rw [map_zero,toJets_eval]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((power_at _ _ y).le (h y hy))

theorem toJets_trace (h : IsFormal R) (k : IsCompact K) (n : ℕ)
    (i : K ⊆ (U : Set R.space)) (s : Ringed.Sections R.space U) :
    Compact.traceEquiv h k n (toJets R K n (ofOpen i s)) =
      ofOpen (R := stage R n) (K := Compact.onStage R K n)
        (U := (thick (ideal R) n).pre U) (fun _ hy => i hy)
        ((thick (ideal R) n).restriction U s) :=
  Near.ext fun p hp => Compact.finiteStalk_germ n p (i hp) s

end Near

end ANNS.ChapterIV.SteinLimit

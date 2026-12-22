module

public import ANNSUedaBridge.FormalIVSuccessive
public import ANNSUedaBridge.FormalIVOpenLift

/-! # ANNS IV.2.14. Lifting a section of a lower order inside a fixed complex space -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

open JetStage
variable {m n : ℕ}

def doubleStage (e : m ≤ n) (s : Stage R K m) :
    Stage (stage R n) (onStage R K n) m := by
  let J := thick (ideal R) n
  let val (p : onStage R K n) : R.space := (topEquiv R n).symm p.val
  have c : Continuous val := (topEquiv R n).symm.continuous.comp continuous_subtypeVal
  refine ⟨fun q => nested e q.val.val
    (stageEval m (val q.val) q.val.property s),?_⟩
  intro q
  obtain ⟨V,t,hv,d⟩ := stage_local s (x := val q.val) q.val.property
  refine ⟨J.pre V,J.restriction V t,hv,?_⟩
  filter_upwards [c.continuousAt.eventually d] with z hz
  intro _ b
  exact (congrArg (nested e z.val) (hz z.property b)).trans
    (congrArg (Tower.take _ m) (J.germRestrict_apply z.val b t))

theorem doubleStage_eval (e : m ≤ n) (s : Stage R K m)
    (p : (thick (ideal R) n).base) (hp : p.val ∈ K) :
    stageEval m (R := stage R n) (K := onStage R K n) p hp (doubleStage e s) =
      nested e p (stageEval m p.val hp s) := rfl

theorem doubleStage_injective (e : m ≤ n) :
    Injective (doubleStage (R := R) (K := K) e) := by
  intro s t a
  apply stage_ext
  intro y hy
  apply (nested_bijective e (place R n y)).1
  exact congrArg (stageEval m (R := stage R n) (K := onStage R K n) (place R n y) hy) a

theorem doubleStage_recut (h : IsFormal R) (k : IsCompact K) (e : m ≤ n)
    (s : Stage R K n) :
    doubleStage e (recut R K e s) =
      Near.toJets (stage R n) (onStage R K n) m (traceEquiv h k n s) := by
  apply stage_ext
  intro p hp
  let q : (thick (ideal R) n).base := p
  exact nested_lower e q (stageEval n q.val hp s)

theorem recut_onto (h : IsFormal R) (k : IsCompact K) (e : m ≤ n)
    (a : Surjective (Near.toJets (stage R n) (onStage R K n) m)) :
    Surjective (recut R K e) := by
  intro s
  obtain ⟨u,hu⟩ := a (doubleStage e s)
  obtain ⟨t,rfl⟩ := (traceEquiv h k n).surjective u
  exact ⟨t,doubleStage_injective e ((doubleStage_recut h k e t).trans hu)⟩

end Compact

end ANNS.ChapterIV.SteinLimit

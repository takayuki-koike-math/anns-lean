module

public import ANNSUedaBridge.FormalIVStageRings
public import ANNSUedaBridge.FormalIVSupport
public import ANNSUedaBridge.FormalIVCompactLift

/-! # ANNS IV.2.14. Common representatives on the finite analytic spaces -/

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

abbrev Traces (R : LocRingSpC) (K : Set R.space) (n : ℕ) :=
  Near.Sec (stage R n) (onStage R K n)

def stageFamily {n : ℕ} (s : Stage R K n) :
    Near.Family (stage R n) (onStage R K n) :=
  fun p => finiteStalk R n p.val (stageEval n ((topEquiv R n).symm p.val) p.property s)

theorem stageFamily_local {n : ℕ} (s : Stage R K n) :
    Near.Local (stageFamily s) := by
  intro z hz
  let p : (thick (ideal R) n).base := z
  obtain ⟨U,f,hu,e⟩ := stage_local (x := p.val) s hz
  obtain ⟨W,hw,o,t⟩ := eventually_nhds_iff.mp e
  let V : Opens R.space := U ⊓ ⟨W,o⟩
  let i : V ≤ U := inf_le_left
  let J := thick (ideal R) n
  have j : J.pre V ≤ J.pre U := fun _ hy => i hy
  refine ⟨J.pre V,(stage R n).space.presheaf.map (homOfLE j).op
    (J.restriction U f),⟨hu,t⟩,?_⟩
  intro y hy b
  let q : (thick (ideal R) n).base := y
  have a : q.val ∈ V := b
  exact (congrArg (finiteStalk R n q) (hw q.val a.2 hy a.1)).trans
    ((finiteStalk_germ n q a.1 f).trans (germAt_res j b _).symm)

def stageTrace (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    Stage R K n →+* Traces R K n where
  toFun s := by
    let _ := (h.finite n).hausdorff
    exact ⟨stageFamily s,Near.represented (onStage_compact k n) (stageFamily_local s)⟩
  map_one' := Subtype.ext (funext fun p => map_one (finiteStalk R n p.val))
  map_zero' := Subtype.ext (funext fun p => map_zero (finiteStalk R n p.val))
  map_add' _ _ := Subtype.ext (funext fun p => map_add (finiteStalk R n p.val) _ _)
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul (finiteStalk R n p.val) _ _)

theorem stageTrace_eval (h : IsFormal R) (k : IsCompact K) (n : ℕ) (s : Stage R K n)
    (p : (thick (ideal R) n).base) (hp : p.val ∈ K) :
    Near.ev (K := onStage R K n) (x := p) hp (stageTrace h k n s) =
      finiteStalk R n p (stageEval n p.val hp s) := rfl

theorem stageTrace_injective (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    Injective (stageTrace h k n) := by
  intro s t e
  apply stage_ext
  intro y hy
  apply (finiteStalk R n (place R n y)).injective
  exact congrArg (Near.ev (R := stage R n) (K := onStage R K n) (x := place R n y) hy) e

end Compact

end ANNS.ChapterIV.SteinLimit

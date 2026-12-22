module

public import ANNSUedaBridge.FormalIVToReduction
public import ANNSUedaBridge.FormalIVSupport

/-! # ANNS IV.2.14–16. Identifying the reduced functions on the common underlying space -/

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


open ValueTransport JetStage

def through (R : LocRingSpC) (m n : ℕ) : (stage R m).space ≃ₜ (stage R n).space :=
  (topEquiv R m).symm.trans (topEquiv R n)

theorem morphism (h : IsFormal R) (m n : ℕ) :
    ∃ b : Reduction.object (stage R m) ⟶ Reduction.object (stage R n),
      ∀ p, b.val.base ((Reduction.topology (stage R m)).symm p) =
        (Reduction.topology (stage R n)).symm (through R m n p) := by
  let J := thick (ideal R) m
  let T := stage R m
  let f := Reduction.inclusion T ≫ J.inclusionMap
  let e := (Reduction.topology T).trans (topEquiv R m).symm
  have i : IsInducing f.val.base := e.isInducing
  have v : Surjective f.val.base := e.surjective
  obtain ⟨b,y⟩ := into_stage f (Reduction.complex (h.finite m)) (Reduction.reduced T) i v n
  refine ⟨b,fun p => ?_⟩
  exact (Reduction.topology (stage R n)).injective
    ((topEquiv R n).symm.injective (y ((Reduction.topology T).symm p)))

theorem pulls (h : IsFormal R) (m n : ℕ) :
    Pull (ThickModel.functions (h.finite m)) (ThickModel.functions (h.finite n))
      (through R m n) := by
  obtain ⟨b,t⟩ := morphism h m n
  exact from_reduced (h.finite m) (h.finite n) (through R m n) b t

theorem stein_stage (h : IsFormal R) {m : ℕ} (s : SteinSpace (stage R m)) (n : ℕ) :
    SteinSpace (stage R n) :=
  stein_space (h.finite n) (h.finite m) (through R n m) (pulls h n m) (pulls h m n) s

end Compact

end ANNS.ChapterIV.SteinLimit

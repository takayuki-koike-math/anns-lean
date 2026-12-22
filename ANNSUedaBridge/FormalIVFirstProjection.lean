module

public import ANNSUedaBridge.FormalIVTruncatedGerm
public import ANNSUedaBridge.FormalIVFirstOrderIdeal
public import ANNSUedaBridge.FormalIVGeneratedTrace

/-! # ANNS IV.2.16. Compact first-order ideal and its image in each finite jet -/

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

theorem HasSteinBasis.defining_near {h : IsFormal R} (a : HasSteinBasis h K) (n : ℕ) :
    (defining R K).map (nearProjection h a.compact n) =
      Near.idealOn (ideal (stage R n)) (onStage R K n) := by
  have c : (recut R K (Nat.zero_le n)).comp (truncate R K n) = truncate R K 0 :=
    RingHom.ext fun s => JetStage.recut_truncate _ s
  have d : (defining R K).map (truncate R K n) = RingHom.ker (recut R K (Nat.zero_le n)) := by
    rw [defining, ← c]
    exact onto_kernel _ (a.truncate_onto n) _
  rw [nearProjection,← Ideal.map_map,d,recut_kernel_zero h a.compact,Ideal.map_symm]
  exact Ideal.map_comap_of_surjective (traceEquiv h a.compact n).toRingHom
    (traceEquiv h a.compact n).surjective _

theorem HasSteinBasis.image_at {h : IsFormal R} (a : HasSteinBasis h K)
    (u : x ∈ interior K) (n : ℕ) :
    ((defining R K).map (atPoint h u)).map ((thick (ideal R) n).germRestrict (place R n x)) =
      ((ideal R).atPoint x).map ((thick (ideal R) n).germRestrict (place R n x)) := by
  have e : ((ideal R).atPoint x).map ((thick (ideal R) n).germRestrict (place R n x)) =
      (ideal (stage R n)).atPoint (place R n x) := finite_ideal R n (place R n x)
  rw [e,Ideal.map_map,← nearProjection_eval h a.compact n u,← Ideal.map_map,a.defining_near]
  exact (a n).map_ideal (Intrinsic.coherent (h.finite n))
    (x := place R n x) (show x ∈ K from interior_subset u)

end Compact

end ANNS.ChapterIV.SteinLimit

module

public import ANNSUedaBridge.FormalIVBlockSigns
public import ANNSUedaBridge.FormalIVReducedOpen
public import ANNSUedaBridge.FormalIVNearNoetherian

/-! # ANNS IV.2.14. Arbitrarily small semianalytic Stein compacta in reduced complex spaces -/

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

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open ComplexTangent ReducedFunctions
open Oka.Stein Oka.Grauert
open Along ANNS.ChapterIV.SteinLimit.Poly
variable {r : ℝ}

theorem local_presentation (h : IsComplexSpace R) (d : Reduced R) (P : QuotientPatch R x) :
    Oka.Stein.Presentation (onOpen (functions h d) (OpenLift.image P.i)) (location P) := by
  let t := P.ideal.isComplexSpace (example_2_3_domain P.domain) P.coherent.1
  exact Oka.Grauert.Chart.presentation (open_chart P.i h d t)
    (presentation P.ideal t (ReducedFunctions.reduced_open P.i d) P.coherent)

/-- The closed block gives a compact neighbourhood. Each larger open
block sufficiently close to it is Stein on the reduction. -/
theorem small_reduced (h : IsComplexSpace R) (d : Reduced R) (u : x ∈ U) :
    ∃ K : Set R.space, Near.SteinAround h K ∧ Frisch.Semianalytic R K ∧
      x ∈ interior K ∧ K ⊆ (U : Set R.space) := by
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  let P := h.patch x
  let p : OpenLift.image P.i := ⟨x,P.center,P.atCenter⟩
  obtain ⟨r,hr,c,i,w,b⟩ := ANNS.ChapterIV.SteinLimit.Poly.small (p := p) (W := U) (local_presentation h d P) u
  refine ⟨_,⟨c,?_⟩,block_semi P _ hr.le,i,w⟩
  intro V l
  obtain ⟨D,v,t,s⟩ := b V l
  exact ⟨D,v,t,ValueTransport.reduced_open h d s⟩

end Frisch

end ANNS.ChapterIV.SteinLimit

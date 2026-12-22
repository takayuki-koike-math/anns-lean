module

public import ANNSUedaBridge.FormalIVSteinIdeal

/-! # ANNS IV.2.16. Germs of a defining ideal on a Stein compactum -/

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

namespace Near
variable {R : LocRingSpC} {K : Set R.space} {x : R.space}

/-- The restriction to a single stalk generates the same ideal. -/
theorem SteinAround.map_ideal {h : IsComplexSpace R} (a : SteinAround h K)
    {D : DefiningIdeal R} (m : D.IsCoherent) (u : x ∈ K) :
    (idealOn D K).map (ev u) = D.atPoint x := by
  obtain ⟨V,_,v,_,r,s,g⟩ := a.ideal_generators (U := ⊤) m (fun _ _ => trivial)
  rw [a.span_near m s v g,Ideal.map_span,← range_comp,g x (v u)]
  rfl

end Near


end ANNS.ChapterIV.SteinLimit

module

public import ANNSUedaBridge.JetCohomologySupport
public import ANNSUedaBridge.JetCohomologyClosed

/-! # ANNS IV.2.28. Passing from the ambient quotients to the inverse images on the center -/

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
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


open FormalSpace
variable {J : DefiningIdeal R}

def directIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) (n : ℕ) :
    (additive R).obj (Powers.quotient J M n) ≅ (pushed J.j).obj
      ((additive (object J)).obj (sheaf J (Powers.quotient J M n))) := by
  letI := Powers.finite_push h hj hm n
  exact asIso (abUnit J _)

/-- On each finite quotient, completion followed by closed direct
image recovers the quotient itself, compatibly with its transition maps. -/
def directTower (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    Powers.stages J M ⋙ additive R ≅
      Powers.stages J M ⋙ completion J ⋙ additive (object J) ⋙ pushed J.j :=
  NatIso.ofComponents (fun n => directIso h hj hm n.unop)
    (fun f => abUnit_natural J ((Powers.stages J M).map f))

theorem center_post (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (q : ℕ) :
    IsIso (limit.post (Powers.inverseSystem J M) (groups J.base q)) := by
  let _ := h.hausdorff
  let _ : T2Space J.base := inferInstanceAs (T2Space J.support)
  have a := post_diagram (X := R.space.toTopCat) (directTower h hj hm) (groups R.space.toTopCat q)
    (ambient_jets h hj hm k q)
  have b := post_closed J.j (finiteInclusion J) q (underlying (Powers.system J M)) a
  exact post_diagram (X := J.base) (Powers.systemIso h hj hm).symm (groups J.base q) b

end JetCohomology
end ANNS.ChapterIV.SteinLimit

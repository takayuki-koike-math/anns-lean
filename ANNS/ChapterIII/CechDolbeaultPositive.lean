module

public import ANNS.ChapterIII.CechLadderTopology
public import ANNS.ChapterIII.CechLadderSign

/-! # ANNS III.2.161, (218). Positive-degree comparison without separation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace DolbeaultTopology

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000


open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)
open FormTopology
variable {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

open Bidegree
open Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X} {W T : Opens X}

open ANNS.ChapterIII.CechLadder
attribute [local instance] topologySec scalarSec
variable [AddCommGroup Y] [Module ℂ Y]

open LocalDeRham
variable {i j : ℕ}
set_option maxHeartbeats 3250000

variable [T2Space X] [SigmaCompactSpace X]
attribute [local instance] ANNS.ChapterII.sections_additive ANNS.ChapterII.OrderedCech.has_ext

attribute [local instance] zUniform zScalar
open ANNS.ChapterIII.DolbeaultQuotient
variable (ρ : Refinement (X:=TopCat.of X) U V)

theorem positive [Countable ι] [Countable κ] (u : Leray (ab F) U) (v : iSup V = ⊤)
    (hr : Shrinks ρ) :
    byForms b C D (q+1) = CoherentCech.intrinsic h F.coherent (q+1) := by
  let Z := ↥(ZC h F U (q+1))
  let W := Witness D p κ
  let T := ↥(ZD D p (q+1))
  let R (z : Z) (B : W) (x : T) :=
    Ladder h q C D V (refinedFamily h (q+1) ρ z) B x.val
  refine topology_of_lifts b C D h (q+1) u R ?_ (lift_ladder b C D h q ρ u.1 hr)
    (ResolutionSign.sign (q+1)) (ladder_compare b C D h q ρ u v)
  let L := ContinuousLinearMap.fst ℂ Z (W × T)
  let H := ContinuousLinearMap.snd ℂ Z (W × T)
  let M := (ContinuousLinearMap.fst ℂ W T).comp H
  let N := (ZD D p (q+1)).subtypeL.comp ((ContinuousLinearMap.snd ℂ W T).comp H)
  exact ladder_condition C D h q V
    (fun t => (refined (F:=F) h (q+1) ρ t).comp L) M N

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

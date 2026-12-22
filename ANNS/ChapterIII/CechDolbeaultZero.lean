module

public import ANNS.ChapterIII.CechLadderTopology
public import ANNS.ChapterIII.CechLadderZero

/-! # ANNS III.2.161, (218). The two quotient topologies in degree zero -/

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

theorem zero [Countable ι] [Countable κ] (u : Leray (ab F) U) (v : iSup V = ⊤)
    (ρ : Refinement (X:=TopCat.of X) U V) :
    byForms b C D 0 = CoherentCech.intrinsic h F.coherent 0 := by
  let Z := ↥(ZC h F U 0)
  let W := Witness D p κ
  let T := ↥(ZD D p 0)
  let R (z : Z) (_ : W) (x : T) := Zeroth h C D V (refinedFamily h 0 ρ z) x.val
  refine topology_of_lifts b C D h 0 u R ?_ ?_ 1 ?_
  · let L := ContinuousLinearMap.fst ℂ Z (W × T)
    let H := ContinuousLinearMap.snd ℂ Z (W × T)
    let N := (ZD D p 0).subtypeL.comp ((ContinuousLinearMap.snd ℂ W T).comp H)
    refine Condition.all fun t => ?_
    exact weak_eq 0 (weak_global D 0 (cut V t) N)
      (weak_edge C h _ ((refined (F:=F) h 0 ρ t).comp L))
  · intro z
    exact ⟨0,zero_lift b C D h ρ v z⟩
  · intro z _ x ex
    rw [one_smul]
    exact zero_compare b C D h ρ u v z x ex

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

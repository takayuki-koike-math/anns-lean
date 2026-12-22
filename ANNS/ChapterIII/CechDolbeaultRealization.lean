module

public import ANNS.ChapterIII.CechDolbeaultHomeo

/-! # ANNS III.2.161, (218). The topologies of III.2.115 and (218) on the original groups -/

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
variable [T2Space X] [SigmaCompactSpace X] {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

variable {ι : Type} {U : ι → Opens X} [Countable ι]

/-- From the actual Čech quotient to the Dolbeault group with the
    topology of Definition III.2.115. -/
def toDolbeault (u : Leray (ab F) U) :
    let _ := CoherentCech.scalars h F.coherent U q
    let _ := CoherentCech.topology h F.coherent U q
    let _ := D.topo p q
    CoherentCech.Classes h F.coherent U q ≃L[ℂ] Dol E.data p q := by
  let _ := CoherentCech.scalars h F.coherent U q
  let _ := CoherentCech.topology h F.coherent U q
  let _ := D.topo p q
  exact (comparison b C D h q u).trans (D.realization p q)

theorem toDolbeault_class (u : Leray (ab F) U) (z : CoherentCech.Classes h F.coherent U q) :
    sheafComparison b C q (toDolbeault b C D h q u z) =
      CoherentCech.derived h F.coherent u q z :=
  comparison_class b C D h q u z

include b C in
theorem closed_range_iff (u : Leray (ab F) U) :
    let _ := CoherentCech.topology h F.coherent U (q+1)
    T2Space (CoherentCech.Classes h F.coherent U (q+1)) ↔
      IsClosed ((D.differential p q).range : Set (D.Global p (q+1))) :=
  (hausdorff_iff b C D h (q+1) u).trans (D.hausdorff_succ p q)

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.CechLadderOutput

/-! # ANNS III.2.161, (218). Identification in the underlying derived functor -/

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

open Oka.Grauert.Serre CartanSerre
open ANNS.ChapterII.Underlying
variable (u : Leray (ab F) U) (v : iSup V = ⊤)

theorem encoded_closed (z : Family h F U q) (hz : OrderedCech.Comparison.d (ab F) U q z = 0) :
    OrderedCech.Comparison.d (CechSign.ab (coeff E.data b p)) U q (encoded b C h q U z) = 0 := by
  unfold encoded
  erw [d_cm,hz,map_zero]

omit [T2Space X] [SigmaCompactSpace X] in
theorem classC_refine (z : ZC h F U q) :
    compare F.sheaf q (classC h q u z) =
      kappa (ab F) q v (cl (refinedFamily h q ρ z) (refined_closed h q ρ z)) := by
  have hz : OrderedCech.Comparison.d (ab F) U q z.val = 0 := z.property
  refine (CoherentCech.derived_compare h F.coherent u q
    (CoherentCech.classOfCycle h F.coherent U q z)).trans ?_
  exact (kappa_refine ρ u.1 v (cl z.val hz)).symm.trans
    (congrArg (kappa (ab F) q v) (cl_pull (F:=ab F) ρ z.val hz))


end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

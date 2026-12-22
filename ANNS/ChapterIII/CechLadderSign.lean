module

public import ANNS.ChapterIII.CechLadderComparison
public import ANNS.ChapterIII.CechLadderExists

/-! # ANNS III.2.161, (218). Compatibility, including the sign of A.1.5 -/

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

theorem ladder_compare (u : Leray (ab F) U) (v : iSup V = ⊤)
    (z : ZC h F U (q+1)) (B : Witness D p κ) (x : ZD D p (q+1))
    (e : Ladder h q C D V (refinedFamily h (q+1) ρ z) B x.val) :
    classC h (q+1) u z = classD b C D (q+1) (ResolutionSign.sign (q+1) • x) := by
  let _ := b.charted
  let _ := b.real ∞
  let P := diagramA E.data b p
  let f : NonnegativeCohomology.cycles P.δ (q+1) := x
  obtain ⟨s,hs⟩ := P.exists_cycle _ f
  have he := (ladder_iff b C D h q V _ B x.val).mp e
  have st : CechSign.Steps P.K V 0 q
      (CechSign.push V P.ι (q+1) (encoded b C h (q+1) V (refinedFamily h (q+1) ρ z))) q s := by
    apply to_steps (B:=localize V (raw b D B)) (zero_add q)
    exact Eq.mpr (congrArg (Eqs (localize V (raw b D B)) 0 q
      (CechSign.push V P.ι (q+1) (encoded b C h (q+1) V (refinedFamily h (q+1) ρ z))) q) hs) he
  have k := P.ordinary_steps (resolutionA E.data b p) v _
    (encoded_closed b C h (q+1) _ (refined_closed h (q+1) ρ z)) s f hs st
  refine (compare_ordinary b C h (q+1) ρ u v z).trans ?_
  apply congrArg (sheafComparison b C (q+1))
  refine k.trans ?_
  exact (map_zsmul ((D.algebraic p (q+1)).toLinearMap.comp
    (classOf (delta (D.differential p)) (square (D.differential p) (D.differential_sq p))
      (q+1))) (ResolutionSign.sign (q+1)) x).symm

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

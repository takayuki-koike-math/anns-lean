module

public import ANNS.ChapterIII.CechLadderOutput
public import ANNS.ChapterIII.CechResolutionCycles

/-! # ANNS III.2.161, (218). Realization by smooth cycles in every positive degree -/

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

include b in
theorem lift_ladder (u : iSup U = ⊤) (hr : Shrinks ρ) (z : ZC h F U (q+1)) :
    ∃ (B : Witness D p κ) (x : ZD D p (q+1)),
      Ladder h q C D V (refinedFamily h (q+1) ρ z) B x.val := by
  let _ := b.charted
  let _ := b.real ∞
  let P := diagramA E.data b p
  have hz : OrderedCech.Comparison.d (ab F) U (q+1) z.val = 0 := z.property
  have hc : OrderedCech.Comparison.d (CechSign.ab (coeff E.data b p)) U (q+1)
      (encoded b C h (q+1) U z.val) = 0 := by
    unfold encoded
    erw [d_cm,hz,map_zero]
  obtain ⟨Y,s,e⟩ := lift_descent P (resolutionA E.data b p) u ρ hr _ hc
  let B : Witness D p κ := Y
  let x : ZD D p (q+1) := ⟨P.globalValue (q+1) s,DolbeaultRows.global_closed P _ s⟩
  refine ⟨B,x,(ladder_iff b C D h q V _ B x.val).mpr ?_⟩
  have he : encoded b C h (q+1) V (refinedFamily h (q+1) ρ z) =
      pull (CechSign.ab (coeff E.data b p)).obj ρ (q+1) (encoded b C h (q+1) U z.val) :=
    cm_pull ρ (additiveIso b C).hom z.val
  erw [he]
  exact e

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

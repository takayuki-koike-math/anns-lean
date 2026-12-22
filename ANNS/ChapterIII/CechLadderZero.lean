module

public import ANNS.ChapterIII.CechLadderComparison
public import ANNS.ChapterIII.CechResolutionGlue

/-! # ANNS III.2.161, (218). The two degree-zero augmentations -/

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

def Zeroth (C : E.data.Encoding F.data p) (D : Cover E.data) (V : κ → Opens X)
    (a : Family h F V 0) (f : D.Global p 0) : Prop :=
  ∀ t : Fin 1 → κ, restrictGlobal D 0 (cut V t) f = edge h C (cut V t) (a t)

theorem zero_iff (V : κ → Opens X) (a : Family h F V 0) (f : D.Global p 0) :
    let _ := b.charted
    let _ := b.real ∞
    Zeroth h C D V a f ↔
      CechSign.push V (diagramA E.data b p).ι 0 (encoded b C h 0 V a) =
      CechSign.aug ((diagramA E.data b p).K.X 0) V (D.readForm p 0 f) := by
  let _ := b.charted
  let _ := b.real ∞
  exact ⟨fun e => funext fun t => (read_first b C h 0 V a t).trans
        ((e t).symm.trans (read_last b D 0 V f t).symm),
      fun e t => (read_last b D 0 V f t).symm.trans
        ((congrFun e t).symm.trans (read_first b C h 0 V a t))⟩

include b in
theorem zero_lift (v : iSup V = ⊤) (z : ZC h F U 0) :
    ∃ x : ZD D p 0, Zeroth h C D V (refinedFamily h 0 ρ z) x.val := by
  let _ := b.charted
  let _ := b.real ∞
  let P := diagramA E.data b p
  obtain ⟨x,e⟩ := DolbeaultRows.exists_aug P (resolutionA E.data b p) v
    (encoded b C h 0 V (refinedFamily h 0 ρ z)) (encoded_closed b C h 0 _ (refined_closed h 0 ρ z))
  exact ⟨x,(zero_iff b C D h V _ x.val).mpr e⟩

theorem zero_compare (u : Leray (ab F) U) (v : iSup V = ⊤)
    (z : ZC h F U 0) (x : ZD D p 0)
    (e : Zeroth h C D V (refinedFamily h 0 ρ z) x.val) :
    classC h 0 u z = classD b C D 0 x := by
  let _ := b.charted
  let _ := b.real ∞
  let P := diagramA E.data b p
  let f : NonnegativeCohomology.cycles P.δ 0 := x
  have k := DolbeaultRows.ordinary_aug P (resolutionA E.data b p) v _
    (encoded_closed b C h 0 _ (refined_closed h 0 ρ z)) f ((zero_iff b C D h V _ x.val).mp e)
  exact (compare_ordinary b C h 0 ρ u v z).trans (congrArg (sheafComparison b C 0) k)

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

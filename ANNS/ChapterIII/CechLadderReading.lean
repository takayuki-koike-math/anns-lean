module

public import ANNS.ChapterIII.CechClosedLadder
public import ANNS.ChapterII.CechSignTransport

/-! # ANNS III.2.161, (218). Fibrewise reading of the augmentation -/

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

abbrev encoded (V : κ → Opens X) (a : Family h F V q) :
    CechSign.C (coeff E.data b p) V q :=
  cm V (additiveIso b C).hom q a

theorem read_first (V : κ → Opens X) (a : Family h F V q) (t : Fin (q+1) → κ) :
    let _ := b.charted
    let _ := b.real ∞
    CechSign.push V (diagramA E.data b p).ι q (encoded b C h q V a) t =
      edge h C (cut V t) (a t) := by
  let _ := b.charted
  let _ := b.real ∞
  exact read_encode b C (cut V t) (F.data.fromSheaf _ (a t))

theorem read_last (V : κ → Opens X) (f : D.Global p q) (t : Fin 1 → κ) :
    let _ := b.charted
    let _ := b.real ∞
    CechSign.aug ((diagramA E.data b p).K.X q) V (D.readForm p q f) t =
      restrictGlobal D q (cut V t) f := by
  let _ := b.charted
  let _ := b.real ∞
  rfl

include b in
theorem ladder_iff (V : κ → Opens X) (a : Family h F V (q+1))
    (B : Witness D p κ) (f : D.Global p (q+1)) :
    let _ := b.charted
    let _ := b.real ∞
    Ladder h q C D V a B f ↔
      Eqs (localize V (raw b D B)) 0 q
        (CechSign.push V (diagramA E.data b p).ι (q+1) (encoded b C h (q+1) V a)) q
        (D.readForm p (q+1) f) := by
  let _ := b.charted
  let _ := b.real ∞
  dsimp only
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    constructor
    · exact funext fun t => (horizontal_read b D V B 0 q t).trans
        ((h₁ t).trans (read_first b C h (q+1) V a t).symm)
    · exact fun i j _ hij => funext fun t => (horizontal_read b D V B (i+1) j t).trans
        ((h₂ i j hij t).trans (vertical_read b D V B i (j+1) t).symm)
    · exact funext fun t => (vertical_read b D V B q 0 t).trans
        ((h₃ t).trans (read_last b D (q+1) V f t).symm)
  · intro e
    exact ⟨fun t => (horizontal_read b D V B 0 q t).symm.trans
        ((congrFun e.first t).trans (read_first b C h (q+1) V a t)),
      fun i j hij t => (horizontal_read b D V B (i+1) j t).symm.trans
        ((congrFun (e.middle i j (Nat.zero_le _) hij) t).trans (vertical_read b D V B i (j+1) t)),
      fun t => (vertical_read b D V B q 0 t).symm.trans
        ((congrFun e.last t).trans (read_last b D (q+1) V f t))⟩

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

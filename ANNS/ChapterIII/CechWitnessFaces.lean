module

public import ANNS.ChapterIII.CechClosedForms
public import ANNS.ChapterIII.CechGlobalDescent

/-! # ANNS III.2.161, (218). The two faces of a global family of witnesses -/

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

/-- Only the antidiagonal i + j = q - 1 enters the equations. -/
abbrev Witness (D : Cover E.data) (p : ℕ) (κ : Type) :=
  ∀ i j : ℕ, (Fin (j+1) → κ) → D.Global p i

def slot (i j : ℕ) (t : Fin (j+1) → κ) :
    Witness D p κ →L[ℂ] D.Global p i where
  toFun B := B i j t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply t).comp ((continuous_apply j).comp (continuous_apply i))

def alt (i j : ℕ) (t : Fin (j+2) → κ) : Witness D p κ →L[ℂ] D.Global p i :=
  ∑ a : Fin (j+2), (-1 : ℤ)^a.val • slot D i j (t ∘ a.succAbove)

theorem alt_apply (t : Fin (j+2) → κ) (B : Witness D p κ) :
    alt D i j t B = ∑ a : Fin (j+2), (-1 : ℤ)^a.val • B i j (t ∘ a.succAbove) := by
  simp only [alt, sum_apply, smul_apply]
  rfl

def vertical (i j : ℕ) (t : Fin (j+1) → κ) :
    Witness D p κ →L[ℂ] D.Global p (i+1) :=
  (D.differential p i).comp (slot D i j t)

abbrev cut (V : κ → Opens X) {j : ℕ} (t : Fin (j+1) → κ) :=
  meet (X:=TopCat.of X) V t

variable [T2Space X] [SigmaCompactSpace X]

abbrev raw (B : Witness D p κ) :
    let _ := b.charted
    let _ := b.real ∞
    CechLadder.Global (diagramA E.data b p).K κ :=
  let _ := b.charted
  let _ := b.real ∞
  fun i j t => D.readForm p i (B i j t)

theorem horizontal_read (V : κ → Opens X) (B : Witness D p κ) (i j : ℕ)
    (t : Fin (j+2) → κ) :
    let _ := b.charted
    let _ := b.real ∞
    CechLadder.δ (diagramA E.data b p).K V i j (localize V (raw b D B) i j) t =
      restrictGlobal D i (cut V t) (alt D i j t B) := by
  let _ := b.charted
  let _ := b.real ∞
  dsimp only
  unfold CechLadder.δ OrderedCech.Comparison.d
  erw [coboundary_apply,alt_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  erw [map_zsmul]
  rfl

theorem vertical_read (V : κ → Opens X) (B : Witness D p κ) (i j : ℕ)
    (t : Fin (j+1) → κ) :
    let _ := b.charted
    let _ := b.real ∞
    dd (diagramA E.data b p).K V i j (localize V (raw b D B) i j) t =
      restrictGlobal D (i+1) (cut V t) (vertical D i j t B) := by
  let _ := b.charted
  let _ := b.real ∞
  dsimp only
  unfold dd
  erw [Diagram.K_d]
  rfl

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry

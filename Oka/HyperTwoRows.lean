module

public import Oka.HyperRowsEdges

/-! The long exact sequence of a two-row spectral sequence, with the differential given by d₂. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {E : E₂CohomologicalSpectralSequence D} {B : ℕ → D}
variable (t : ∀ i j : ℤ, j < 0 ∨ 1 < j → IsZero ((E.page 2).X (i,j)))
variable (c : ∀ p : ℕ, Convergence E 0 ((p : ℤ)+1) (B p))

def before (p : ℕ) : (c p).obj 1 ≅ LongSequence.left (cross E) p := by
  cases p with
  | zero => exact (firstGr (c 0)).symm
  | succ k => exact bottomGr t k (c (k+1))

def extensionRow (p : ℕ) : ShortRow (LongSequence.left (cross E) p) (B p) (kernel (cross E p)) :=
  (ShortRow.ofExact _ ((c p).exact 1)).transport
    (before t c p) (lastStage t (c p)) (upperGr t p (c p))

def twoRows : LongSequence (bottom E) B (upper E) (cross E) :=
  LongSequence.splice (cross E) (extensionRow t c)
end Oka.Grauert.Hyper.Pages

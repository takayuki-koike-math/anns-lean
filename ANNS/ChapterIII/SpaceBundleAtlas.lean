module

public import ANNS.ChapterIII.ContinuousMatrices
public import ANNS.ChapterIII.BundleFromCocycle
public import ANNS.ChapterII.RankDescentRefinedGauge

/-! # ANNS III.2.58. Linear atlases on a reduced space with transitions in the original structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

abbrev Charts (X : LocRingSpC) (r : ℕ) (ι : Type) (V : X.space → Type)
    [TopologicalSpace (TotalSpace (H r) V)] :=
  CousinData.Atlas ι X.space (TotalSpace (H r) V) (LinearGroup r) (H r) (π (H r) V)

/-- Atlases carry the matrices before evaluation. On reduced spaces their
cocycle law follows already from the change of charts, see `ofAtlas`. -/
structure Object (X : LocRingSpC) (r : ℕ) where
  V : X.space → Type
  [add : ∀ x, AddCommGroup (V x)]
  [scalar : ∀ x, Module ℂ (V x)]
  [top : TopologicalSpace (TotalSpace (H r) V)]
  A : Data X r
  charts : Charts X r A.I V
  linear : ∀ i, (charts.trivialization i).IsLinear ℂ
  base : ∀ i, (charts.trivialization i).baseSet = (A.U i).carrier
  change : ∀ i j x, x ∈ A.U i → x ∈ A.U j →
    charts.transition i j x = realize X (A.matrix i j) x

attribute [instance] Object.add Object.scalar Object.top

namespace Object
variable (P : Object X r)

abbrev Total := TotalSpace (H r) P.V

abbrev proj : P.Total → X.space := π (H r) P.V

theorem mem (i : P.A.I) {x : X.space} :
    x ∈ (P.charts.trivialization i).baseSet ↔ x ∈ P.A.U i := by
  rw [P.base]; rfl

theorem memU (i : P.A.I) {x : X.space} :
    x ∈ P.charts.cocycle.U i ↔ x ∈ P.A.U i := P.mem i

theorem coord (i j : P.A.I) (x : X.space) (hi : x ∈ P.A.U i) (hj : x ∈ P.A.U j) :
    P.charts.cocycle.transition i j x = realize X (P.A.matrix i j) x :=
  P.change i j x hi hj

end Object

def ofData (h : IsComplexSpace X) (A : Data X r) : Object X r where
  V := (CousinData.Vector.vectorCore (pointwise h A)).Fiber
  add := fun _ ↦ inferInstanceAs (AddCommGroup (H r))
  scalar := fun _ ↦ inferInstanceAs (Module ℂ (H r))
  A := A
  charts := ((CousinData.Datum.mk A.I (pointwise h A)).bundle (H r)).atlas
  linear i := by
    change ((CousinData.Vector.vectorCore (pointwise h A)).localTriv i).IsLinear ℂ
    infer_instance
  base _ := rfl
  change _ _ _ _ _ := rfl

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry

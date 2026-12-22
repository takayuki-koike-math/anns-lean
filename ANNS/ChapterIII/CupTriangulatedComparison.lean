module

public import ANNS.ChapterIII.CupTriangulable
public import ANNS.ChapterIII.CupFundamentalUniqueness

/-! # ANNS (202)–(203) with a single fine oriented triangulation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


variable [T2Space M] [CompactSpace M]

/-- One oriented triangulation of the requested size computes all integral
top-degree evaluations for this atlas. -/
theorem cells_for_cover (b : A.Pure n) {I : Type} (U : I → Opens M) (hU : iSup U = ⊤) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A (2*n) Y (Fin N)) (l : Y _⦋0⦌ → I),
      R.D.Small U l ∧ integralDegree b = R.fundamentalValue := by
  obtain ⟨Y,N,R,l,h⟩ := triangulable_of_pure b U hU
  exact ⟨Y,N,R,l,h,integralDegree_eq_cells b R⟩

/-- Simultaneous version of the original Picard comparison. -/
theorem pairing_ordinary_cells (b : A.Pure n) {I : Type} (U : I → Opens M) (hU : iSup U = ⊤) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A (2*n) Y (Fin N)) (l : Y _⦋0⦌ → I),
      R.D.Small U l ∧ ∀ L : Fin n → Picard.Classes A.object,
        pairing b (triangulable_of_pure b) L = R.fundamentalValue (classProduct A L) := by
  obtain ⟨Y,N,R,l,h,he⟩ := cells_for_cover b U hU
  refine ⟨Y,N,R,l,h,fun L => ?_⟩
  rw [← integralPairing_eq,integralPairing_ordinary,he]

theorem formula_203_cells (b : A.Pure n) {I : Type} (U : I → Opens M) (hU : iSup U = ⊤) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A (2*n) Y (Fin N)) (l : Y _⦋0⦌ → I),
      R.D.Small U l ∧
      ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b) (f : Fin n → Factor A),
        topNumber g f = (R.fundamentalValue
          (ordinaryProduct fun i => ordinaryC1 (space A) (f i).obj) : ℂ) := by
  obtain ⟨Y,N,R,l,h,he⟩ := cells_for_cover b U hU
  refine ⟨Y,N,R,l,h,?_⟩
  intro _ _ g f
  rw [formula_203_integral,he]

theorem formula_202_cells (b : A.Pure 2) {I : Type} (U : I → Opens M) (hU : iSup U = ⊤) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A 4 Y (Fin N)) (l : Y _⦋0⦌ → I),
      R.D.Small U l ∧
      ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b) (v w : Factor A),
        intersection g v.metric w.metric = (R.fundamentalValue
          (ordinaryCup (ordinaryC1 (space A) v.obj) (ordinaryC1 (space A) w.obj)) : ℂ) := by
  obtain ⟨Y,N,R,l,h,he⟩ := cells_for_cover b U hU
  refine ⟨Y,N,R,l,h,?_⟩
  intro _ _ g v w
  rw [formula_202_integral,he]

end ANNS.ChapterIII.IntersectionCup

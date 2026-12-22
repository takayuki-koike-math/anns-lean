module

public import ANNS.ChapterIII.CupAcyclicCarrier

/-! # Extending face maps on the original small cycle -/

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


open ChartedSubdivision LocalChains
namespace SmallCarrier

def push (F : FaceMap Y (Space A)) : Maps A Y :=
  fun q => SimplicialChains.lift Y q (fun s => unitChain (Space A) (F.app s))

theorem push_gen (F : FaceMap Y (Space A)) (s : Y _⦋q⦌) :
    push F q (unitChain Y s) = unitChain (Space A) (F.app s) := by
  rw [push,unitChain,SimplicialChains.lift_generator]

theorem push_comm (F : FaceMap Y (Space A)) (q : ℕ) (z : Chain Y (q+1)) :
    LocalChains.d q (push F (q+1) z) = push F q (delta Y q z) := by
  suffices h : (LocalChains.d q).comp (push F (q+1)) = (push F q).comp (delta Y q) from
    DFunLike.congr_fun h z
  apply SimplicialChains.linearMap_ext
  intro s
  change LocalChains.d q (push F (q+1) (unitChain Y s)) = push F q (delta Y q (unitChain Y s))
  rw [push_gen,LocalChains.d,SmallCarrier.delta,unitChain,unitChain,
    SimplicialChains.boundary_generator,SimplicialChains.boundary_generator,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,← F.face]
  exact congrArg (((-1 : ℤ)^i.val) • ·) (push_gen F _).symm

theorem push_cycle (P : PairedCycle A p) :
    push (lift P.D P.charted) p (chain P.cell P.o) = P.cycle := by
  rw [chain,map_sum,PairedCycle.cycle,chain]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (P.o i • ·) (push_gen (lift P.D P.charted) (P.cell i))

end SmallCarrier

end ANNS.ChapterIII.IntersectionCup

module

public import ANNS.ChapterIII.CupUnconditional

/-! # Subordinate finite representatives of the integral orientation class -/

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


open ChartedSubdivision SubcomplexChains

variable [T2Space M] [CompactSpace M] {b : A.Pure n}

namespace IntegralCycle

omit [T2Space M] in
theorem paired (R : IntegralCycle b) : ∃ P : PairedCycle A (2*n), P.cycle = R.z := by
  obtain ⟨T,ft,σ,o,hu,hp,h⟩ := paired_presentation _ R.closed
  let P : PairedCycle A (2*n) := {
    Y := Space A
    T := T
    finite := ft
    D := diagram A
    charted := charted_diagram A
    cell := σ
    o := o
    unit := hu
    incidence := hp }
  have e (i : T) : (lift P.D P.charted).app (P.cell i) = σ i := by
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact fun x => ((realize (σ i)).choose_spec.2.2 x).symm
  exact ⟨P,(congrArg (fun a => chain a o) (funext e)).trans h⟩

/-- Every open cover admits a finite charted representative with exact
oppositely signed face pairs. There is no assertion of cell injectivity. -/
theorem small_paired (R : IntegralCycle b) {I : Type}
    (B : I → Opens M) (hb : iSup B = ⊤) :
    ∃ (P : PairedCycle A (2*n)) (l : P.Y _⦋0⦌ → I), P.D.Small B l ∧
      (∃ w : Chain (singular M) (2*n+1),
        ((integerComplex (singular M)).d (2*n+1) (2*n)).hom w =
          singularChain R.z - P.ordinary) ∧
      ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)
        (α : ScalarForm A), Hodge.integral g α =
          valueAt ℂ (chain P.cell P.o) (P.D.periods (2*n) α) := by
  obtain ⟨Q,hQ⟩ := R.paired
  obtain ⟨P,l,hd,h⟩ := Q.exists_subordinate B hb
  refine ⟨P,l,hd,?_,?_⟩
  · rw [← hQ,singularChain,Q.to_ordinary]
    exact h.ordinary
  · intro μ hμ g α
    obtain ⟨w,hw⟩ := h
    rw [R.integral g,← P.eval_period,← hQ]
    exact eq_on_cycles w hw (show Z (Space A) ℂ (2*n) from ⟨_,top_periods_closed b α⟩)

end IntegralCycle

theorem small_fundamental_cycle (b : A.Pure n) {I : Type}
    (B : I → Opens M) (hb : iSup B = ⊤) :
    ∃ (P : PairedCycle A (2*n)) (l : P.Y _⦋0⦌ → I), P.D.Small B l ∧
      ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)
        (α : ScalarForm A), Hodge.integral g α =
          valueAt ℂ (chain P.cell P.o) (P.D.periods (2*n) α) := by
  obtain ⟨P,l,hs,_,h⟩ := (integralCycle b).small_paired B hb
  exact ⟨P,l,hs,h⟩

end ANNS.ChapterIII.IntersectionCup

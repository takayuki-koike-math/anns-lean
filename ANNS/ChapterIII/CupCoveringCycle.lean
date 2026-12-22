module

public import ANNS.ChapterIII.CupSmallFundamental

/-! # A single covering cycle for all integral classes and all Picard tuples -/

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


namespace PairedCycle
variable (P : PairedCycle A p)

theorem ordinary_closed : NoBoundary P.ordinary := by
  rw [← P.to_ordinary]
  exact singularClosed P.closed

/-- Same evaluation on ordinary singular cohomology as for oriented cells. -/
def fundamentalValue : Ordinary M p →ₗ[ℤ] ℤ :=
  (evaluate ℤ P.ordinary P.ordinary_closed).comp (singIso M p).symm.toLinearMap

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

/-- A finite representative of integration satisfies the full closed-simplex
covering condition. It may have overlapping images. -/
theorem total_of_integral (P : PairedCycle A (2*n))
    (h : ∀ α : ScalarForm A, Hodge.integral g α =
      valueAt ℂ (chain P.cell P.o) (P.D.periods (2*n) α)) :
    (⋃ i, P.D.param (P.cell i) '' simplex (2*n)) = univ := by
  let K := ⋃ i, P.D.param (P.cell i) '' simplex (2*n)
  have hc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((simplex_isCompact (2*n)).image_of_continuousOn
      (P.D.continuous P.charted (s := P.cell i))).isClosed
  apply eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨α,ha,hne⟩ := exists_local_test g Kᶜ hc.isOpen_compl ⟨x,hx⟩
  apply hne
  rw [h α,valueAt_chain]
  apply Finset.sum_eq_zero
  intro i _
  rw [← P.D.lift_periods_eq P.charted α,periods_avoid ha _ ?_,smul_zero]
  intro y
  exact fun hnot => hnot (mem_iUnion.mpr ⟨i,_,(fromStandard (2*n) y.down).property,rfl⟩)

end PairedCycle

variable [T2Space M] [CompactSpace M]

/-- For each open cover one finite signed cycle covers the whole manifold,
evaluates all integral classes, and realizes every Picard intersection and
every scalar integral. No triangulation is used. -/
theorem integralPairing_fine (b : A.Pure n) {I : Type}
    (U : I → Opens M) (hu : iSup U = ⊤) :
    ∃ (P : PairedCycle A (2*n)) (l : P.Y _⦋0⦌ → I),
      P.D.Small U l ∧ (⋃ i, P.D.param (P.cell i) '' simplex (2*n)) = univ ∧
      integralDegree b = P.fundamentalValue ∧
      (∀ L : Fin n → Picard.Classes A.object,
        integralPairing b L = P.fundamentalValue (classProduct A L)) ∧
      ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)
        (α : ScalarForm A), Hodge.integral g α =
          valueAt ℂ (chain P.cell P.o) (P.D.periods (2*n) α) := by
  obtain ⟨P,l,hs,⟨w,hw⟩,hi⟩ := (integralCycle b).small_paired U hu
  have he : integralDegree b = P.fundamentalValue := by
    apply LinearMap.ext
    intro v
    rw [integralDegree,IntegralCycle.value,PairedCycle.fundamentalValue,
      LinearMap.comp_apply,LinearMap.comp_apply]
    generalize (singIso M (2*n)).symm.toLinearMap v = z
    obtain ⟨a,rfl⟩ := (B (singular M) ℤ _).mkQ_surjective z
    exact eq_on_cycles w hw a
  refine ⟨P,l,hs,?_,he,fun L => ?_,hi⟩
  · let _ := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let g := Tangent.Hermitian.choose b
    exact P.total_of_integral g (hi g)
  · rw [integralPairing_ordinary,he]

end ANNS.ChapterIII.IntersectionCup

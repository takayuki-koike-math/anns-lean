module

public import ANNS.ChapterIII.CupOrientedCells
public import ANNS.ChapterIII.CupNullBoundary

/-! # ANNS III.2, (202)–(203). Evaluation on the fundamental cycle agrees with the manifold integral -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

namespace OrientedCells
variable (R : OrientedCells A p Y T)

omit [T2Space M] in
theorem region_ae (i : T) :
    R.D.param (R.cell i) '' simplex p =ᵐ[dV g] R.region i := by
  obtain ⟨a,ha,ho⟩ := R.oriented i
  exact cell_ae g (R.D.smooth _) a ha ho

omit [T2Space M] in
theorem full : (univ : Set M) =ᵐ[dV g] ⋃ i,R.region i := by
  filter_upwards [ae_all_iff.mpr (fun i => R.region_ae g i)] with x hx
  rw [← R.total,mem_iUnion,mem_iUnion]
  exact exists_congr hx

theorem integral_region (α : ScalarForm A) (i : T) :
    (∫ y in R.region i,Hodge.value g α y ∂dV g) = R.o i • R.D.periods p α (R.cell i) := by
  obtain ⟨a,ha,ho⟩ := R.oriented i
  rw [← Measure.restrict_congr_set (R.region_ae g i)]
  exact R.D.cell_integral g R.charted α _ a ha (R.injective i) (R.unit i) ho

theorem fundamental_integral (α : ScalarForm A) :
    Hodge.integral g α = valueAt ℂ R.fundamental (R.D.periods p α) := by
  have hi := Hodge.Carried.integrable g
    (show Hodge.Carried α univ from fun _ _ _ h => (h trivial).elim) isCompact_univ
  have hs := integral_iUnion_fintype (μ:=dV g) (f:=Hodge.value g α)
    R.region_measurable R.disjoint (fun _ => hi.integrableOn)
  rw [← Measure.restrict_congr_set (R.full g),setIntegral_univ] at hs
  rw [Hodge.integral,hs,fundamental,valueAt_chain]
  exact Finset.sum_congr rfl fun i _ => R.integral_region g α i

end OrientedCells

open ChernData

theorem integral_cup [Finite K] (ks : List K) (R : OrientedCells A (2*ks.length) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (h : R.D.Small (commonOpen E) l) :
    Hodge.integral g (ChernProduct.product (ks.map f)) =
      (R.degree (cupProduct (R.D.classOne R.charted h) ks) : ℂ) := by
  rw [R.fundamental_integral g]
  exact R.D.period_cup R.charted h ks _ R.closed

end ANNS.ChapterIII.IntersectionCup

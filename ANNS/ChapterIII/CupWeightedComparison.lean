module

public import ANNS.ChapterIII.CupMultiplicity

/-! # Integral Chern numbers from a signed covering of degree one -/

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

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}


open ChartedSubdivision
variable {T : Type} [Fintype T]

namespace WeightedCells
variable [T2Space M] [CompactSpace M] (h : IsComplexSpace A.object)

theorem period (P : WeightedCells A p T) [Finite K] (f : K → Factor A) (ks : List K)
    (e : 2*ks.length = p) :
    valueAt ℂ P.cycle ((diagram A).periods p (ChernProduct.product (ks.map f))) =
      (evaluate ℤ P.singularChain P.closed (cupInDegree (singularClass h ∘ f) ks e) : ℂ) := by
  subst p
  have he := congrArg (evaluate ℂ P.cycle P.cycle_closed) (charted_class h f ks)
  rw [evaluate_proj] at he
  refine he.trans ?_
  rw [cupInDegree,← P.eval_charted]
  generalize cohomologyPullback ℤ (charted A).ι _ _ = z
  obtain ⟨a,rfl⟩ := (B (Space A) ℤ _).mkQ_surjective z
  exact value_cast ℂ P.cycle a.val

variable [MeasurableSpace M] [BorelSpace M] {b : A.Pure n} (g : Fundamental.Metric b)

/-- Arbitrary integer multiplicity, without a triangulation. -/
theorem formula_203_mul (P : WeightedCells A (2*n) T) (m : ℤ)
    (hm : ∀ᵐ x ∂dV g,P.multiplicity x = m) (f : Fin n → Factor A) :
    m • topNumber g f =
      (P.value (ordinaryProduct fun i => ordinaryC1 h (f i).obj) : ℂ) := by
  have he := P.period h f (List.ofFn id) (by simp : 2*(List.ofFn
    (id : Fin n → Fin n)).length = 2*n)
  rw [List.map_ofFn,Function.comp_id,← P.integral g _ m hm] at he
  rw [value,ordinaryProduct,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact he

theorem formula_203_one (P : WeightedCells A (2*n) T)
    (hm : ∀ᵐ x ∂dV g,P.multiplicity x = 1) (f : Fin n → Factor A) :
    topNumber g f =
      (P.value (ordinaryProduct fun i => ordinaryC1 h (f i).obj) : ℂ) := by
  simpa only [one_smul] using P.formula_203_mul h g 1 hm f

theorem formula_202_one {a : A.Pure 2} (G : Fundamental.Metric a) (P : WeightedCells A 4 T)
    (hm : ∀ᵐ x ∂dV G,P.multiplicity x = 1) (v w : Factor A) :
    intersection G v.metric w.metric =
      (P.value (ordinaryCup (ordinaryC1 h v.obj) (ordinaryC1 h w.obj)) : ℂ) := by
  rw [← ChernProduct.formula_202,P.formula_203_one h G hm ![v,w],ordinaryProduct_pair]
  rfl

theorem integral_exists_one (P : WeightedCells A (2*n) T)
    (hm : ∀ᵐ x ∂dV g,P.multiplicity x = 1) (f : Fin n → Factor A) :
    ∃! k : ℤ,topNumber g f = (k : ℂ) := by
  have he := P.formula_203_one (space A) g hm f
  exact ⟨_,he,fun _ e => Int.cast_injective (α:=ℂ) (e.symm.trans he)⟩

end WeightedCells

namespace OrientedCells
variable (R : OrientedCells A p Y T)

def weighted : WeightedCells A p T where
  s i := R.D.param (R.cell i)
  o := R.o
  w _ := 1
  sign := TopParameters.signed_of_cells R
  unit := R.unit
  inj := R.injective
  closed := by
    simp only [one_mul]
    exact R.singularClosed

theorem weighted_chain : R.weighted.singularChain = R.singularChain := by
  simp only [WeightedCells.singularChain,weighted,one_mul]
  rfl

theorem weighted_one [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b) :
    ∀ᵐ x ∂dV g,R.weighted.multiplicity x = 1 := by
  filter_upwards [R.full g,ae_all_iff.mpr (fun i => R.region_ae g i)] with x hx he
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hx.mp (mem_univ x))
  rw [WeightedCells.multiplicity,Finset.sum_eq_single i]
  · exact ite_eq_left ((he i).mpr hi)
  · intro j _ hj
    exact ite_eq_right (fun h => Set.disjoint_left.mp (R.disjoint hj) ((he j).mp h) hi)
  · simp

end OrientedCells

end ANNS.ChapterIII.IntersectionCup

module

public import ANNS.ChapterIII.CupTopParameters
public import ANNS.ChapterIII.CupSmallCycles

/-! # Integral comparison on overlapping simplices with signed multiplicity -/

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


open ChartedSubdivision SubcomplexChains TopParameters
variable {T : Type} [Fintype T]

/-- Oriented parametrizations and independent integer weights. The images
may overlap. Only the ordinary signed chain is required to be closed. -/
structure WeightedCells (A : Atlas M) (p : ℕ) (T : Type) [Fintype T] where
  s : T → ModelSpace p → M
  o : T → ℤ
  w : T → ℤ
  sign : ∀ i,Signed A (s i) (o i)
  unit : ∀ i,o i = 1 ∨ o i = -1
  inj : ∀ i,InjOn (s i) (simplex p)
  closed : NoBoundary (chain (fun i => ordinary (sign i)) (fun i => w i * o i))

namespace WeightedCells
variable (P : WeightedCells A p T)

def cycle := chain (fun i => simplexOf (P.sign i)) (fun i => P.w i * P.o i)
def singularChain := chain (fun i => ordinary (P.sign i)) (fun i => P.w i * P.o i)

theorem cycle_closed : NoBoundary P.cycle := by
  intro m e
  apply inclusion_injective (charted A) m
  rw [inclusion_boundary,cycle,inclusion_chain,map_zero]
  exact P.closed m e

def value : Ordinary M p →ₗ[ℤ] ℤ :=
  (evaluate ℤ P.singularChain P.closed).comp (singIso M p).symm.toLinearMap

theorem eval_charted (z : Cohomology (singular M) ℤ p) :
    evaluate ℤ P.cycle P.cycle_closed (cohomologyPullback ℤ (charted A).ι _ z) =
      evaluate ℤ P.singularChain P.closed z := by
  obtain ⟨a,rfl⟩ := (B (singular M) ℤ p).mkQ_surjective z
  rw [pull_inclusion,FaceMap.pull_proj,evaluate_proj,evaluate_proj]
  rw [cycle,singularChain,valueAt_chain,valueAt_chain]
  rfl

def support (i : T) := P.s i '' simplex p

def multiplicity (x : M) : ℤ := ∑ i,if x ∈ P.support i then P.w i else 0

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

theorem integral_cell (α : ScalarForm A) (i : T) :
    (∫ y in P.support i,Hodge.value g α y ∂dV g) =
      P.o i • (diagram A).periods p α (simplexOf (P.sign i)) := by
  let x := simplexOf (P.sign i)
  have he := on_simplex (P.sign i)
  obtain ⟨a,ha,_,ho⟩ := P.sign i
  rw [support,← he.image_eq]
  apply (diagram A).cell_integral g (charted_diagram A) α x a _ _ (P.unit i)
  · exact ho.congr fun _ hx => congrArg a.e (he hx).symm
  · intro y hy
    rw [show (diagram A).param x y = _ from he hy]
    exact ha hy
  · intro u hu v hv e
    change (diagram A).param (simplexOf (P.sign i)) u =
      (diagram A).param (simplexOf (P.sign i)) v at e
    rw [he hu,he hv] at e
    exact P.inj i hu hv e

theorem integral (α : ScalarForm A) (m : ℤ)
    (hm : ∀ᵐ x ∂dV g,P.multiplicity x = m) :
    m • Hodge.integral g α = valueAt ℂ P.cycle ((diagram A).periods p α) := by
  have hi := Hodge.Carried.integrable g
    (show Hodge.Carried α univ from fun _ _ _ h => (h trivial).elim) isCompact_univ
  have hs (i : T) : MeasurableSet (P.support i) :=
    ((simplex_isCompact p).image_of_continuousOn (P.sign i).continuous).measurableSet
  let F := Hodge.value g α
  have he : (fun x => (m : ℂ) * F x) =ᵐ[dV g]
      (fun x => ∑ i,(P.w i : ℂ) * (P.support i).indicator F x) := by
    filter_upwards [hm] with x hx
    rw [← hx,multiplicity,Int.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ P.support i <;> simp [h]
  have ht (i : T) (_ : i ∈ (Finset.univ : Finset T)) :
      Integrable (fun x => (P.w i : ℂ) * (P.support i).indicator F x) (dV g) :=
    (hi.indicator (hs i)).const_mul _
  rw [Hodge.integral,zsmul_eq_mul,← integral_const_mul,integral_congr_ae he,
    integral_finsetSum _ ht,cycle,valueAt_chain]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_indicator (hs i),show F = Hodge.value g α from rfl,
    P.integral_cell g α i,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,mul_assoc]

end WeightedCells

end ANNS.ChapterIII.IntersectionCup

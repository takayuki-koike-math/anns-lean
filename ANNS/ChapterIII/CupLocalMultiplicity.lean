module

public import ANNS.ChapterIII.CupLocalOrientation
public import ANNS.ChapterIII.CupInteriorOpen
public import ANNS.ChapterIII.CupInteriorDense

/-! # Local multiplicity of a finite family with integral coefficients -/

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


open ChartedSubdivision LocalChains TopParameters

namespace TopParameters
variable {T : Type} [Fintype T] {s : T → ModelSpace p → M} {o : T → ℤ}

def countAt (s : T → ModelSpace p → M) (w : T → ℤ) (x : M) : ℤ :=
  ∑ i, if x ∈ s i '' simplex p then w i else 0

def signedSum (h : ∀ i, Signed A (s i) (o i)) (w : T → ℤ) : C A p :=
  chain (fun i => simplexOf (h i)) (fun i => w i * o i)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)
    (h : ∀ i, Signed A (s i) (o i)) (hu : ∀ i, o i = 1 ∨ o i = -1)
    (hi : ∀ i, InjOn (s i) (simplex p)) (w : T → ℤ)

include hu hi in
theorem test_count {U : Set M} {x : M} (hx : x ∈ U)
    (hd : ∀ i, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p))
    {α : ScalarForm A} (ha : Hodge.Carried α U) :
    periodEv p α (signedSum h w) = countAt s w x • Hodge.integral g α := by
  change valueAt ℂ (chain (fun i => simplexOf (h i)) (fun i => w i * o i))
    ((diagram A).periods p α) = _
  rw [valueAt_chain,countAt,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rcases hd i with e|e
  · rw [ite_eq_left (image_mono interior_subset (e hx)),(h i).integral_of_carried g
      (hu i) (hi i) e ha,mul_smul]
  · have hv : (diagram A).periods p α (simplexOf (h i)) = 0 := by
      apply periods_avoid ha
      intro y hy
      exact Set.disjoint_left.mp e hy ⟨_,(fromStandard p y.down).property,rfl⟩
    rw [ite_eq_right (fun a => Set.disjoint_left.mp e hx a),hv,smul_zero,zero_smul]

include hu hi in
theorem count_eq_one {U : Set M} {x : M} (ho : IsOpen U) (hx : x ∈ U)
    (hd : ∀ i, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p))
    (hn : NormalAt g x (signedSum h w)) : countAt s w x = 1 := by
  obtain ⟨V,hv,hx',hv'⟩ := hn
  obtain ⟨α,ha,hne⟩ := exists_local_test g (U ∩ V) (ho.inter hv) ⟨x,hx,hx'⟩
  have he := (test_count g h hu hi w hx hd (carried_mono ha inter_subset_left)).symm.trans
    (hv' α (carried_mono ha inter_subset_right)).symm
  rw [zsmul_eq_mul] at he
  exact Int.cast_injective (α:=ℂ) (mul_right_cancel₀ hne (he.trans
    (by rw [Int.cast_one,one_mul])))

include hu hi in
theorem count_dense {V : Set M} (hn : ∀ x ∈ V, NormalAt g x (signedSum h w)) :
    ∃ D : Set M, IsOpen D ∧ Dense D ∧ ∀ x ∈ D ∩ V, countAt s w x = 1 := by
  obtain ⟨D,ho,hd,hD⟩ := exists_dense_open_dichotomy s
    (fun i => (h i).continuous) (fun i => (h i).interior_open)
  refine ⟨D,ho,hd,?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨U,hu',hx,_,e⟩ := hD x hx
  exact count_eq_one g h hu hi w hu' hx e (hn x hx')

end TopParameters

end ANNS.ChapterIII.IntersectionCup

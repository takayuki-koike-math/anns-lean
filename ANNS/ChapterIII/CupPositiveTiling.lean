module

public import ANNS.ChapterIII.CupLocalMultiplicity
public import ANNS.ChapterIII.CupTopParameters

/-! # Recovering geometric tilings from positive chains -/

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


open ChartedSubdivision LocalChains TopParameters SubcomplexChains
namespace TopParameters
variable {T : Type} [Fintype T] {s : T → ModelSpace p → M} {o : T → ℤ}

theorem total_of_dense [T2Space M] (h : ∀ i, Signed A (s i) (o i))
    {D : Set M} (hd : Dense D) {w : T → ℤ}
    (hw : ∀ x ∈ D, countAt s w x = 1) : (⋃ i, s i '' simplex p) = univ := by
  have hc : IsClosed (⋃ i, s i '' simplex p) := isClosed_iUnion_of_finite fun i =>
    ((simplex_isCompact p).image_of_continuousOn (h i).continuous).isClosed
  have hsub : D ⊆ ⋃ i, s i '' simplex p := by
    intro x hx
    by_contra e
    have he (i : T) : x ∉ s i '' simplex p := fun m => e (mem_iUnion.mpr ⟨i,m⟩)
    simpa [countAt,he] using hw x hx
  exact eq_univ_of_forall fun x => closure_minimal hsub hc (hd x)

theorem disjoint_of_dense (h : ∀ i, Signed A (s i) (o i))
    {V D : Set M} (hv : IsOpen V) (hd : Dense D) {w : T → ℤ}
    (hp : ∀ i, 0 < w i) (hw : ∀ x ∈ D ∩ V, countAt s w x = 1) :
    Pairwise fun i j => Disjoint (V ∩ s i '' interior (simplex p))
      (V ∩ s j '' interior (simplex p)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨hy,hi⟩ ⟨_,hj⟩
  obtain ⟨x,⟨⟨hx,hi⟩,hj⟩,hdx⟩ := hd.inter_open_nonempty _
    ((hv.inter (h i).interior_open).inter (h j).interior_open) ⟨y,⟨hy,hi⟩,hj⟩
  let f := fun k => if x ∈ s k '' simplex p then w k else 0
  have hle : ∑ k ∈ ({i,j} : Finset T), f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      ite_nonneg (hp k).le le_rfl
  have h1 : ∑ k, f k = 1 := hw x ⟨hdx,hx⟩
  rw [Finset.sum_pair hij,h1,show f i = w i from ite_eq_left (image_mono interior_subset hi),
    show f j = w j from ite_eq_left (image_mono interior_subset hj)] at hle
  have := hp i
  have := hp j
  omega

theorem weight_one_of_dense (h : ∀ i, Signed A (s i) (o i))
    {D : Set M} (hd : Dense D) {w : T → ℤ}
    (hp : ∀ i, 0 < w i) (hw : ∀ x ∈ D, countAt s w x = 1) (i : T) : w i = 1 := by
  obtain ⟨x,hi,hx⟩ := hd.inter_open_nonempty _ (h i).interior_open
    ((GeometricIteration.simplex_inside p).image (s i))
  let f := fun k => if x ∈ s k '' simplex p then w k else 0
  have hle : f i ≤ ∑ k, f k :=
    Finset.single_le_sum (f := f) (fun k _ => ite_nonneg (hp k).le le_rfl) (Finset.mem_univ i)
  have h1 : ∑ k, f k = 1 := hw x hx
  rw [h1,show f i = w i from ite_eq_left (image_mono interior_subset hi)] at hle
  have := hp i
  omega

variable [T2Space M] [CompactSpace M]

/-- Positive integer coefficients, ordinary cancellation, and agreement with
the fundamental class suffice to construct all the geometric fields. -/
theorem triangulable_of_positive (b : A.Pure n)
    {s : T → ModelSpace (2*n) → M} (h : ∀ i, Signed A (s i) (o i))
    (hu : ∀ i, o i = 1 ∨ o i = -1) (hi : ∀ i, InjOn (s i) (simplex (2*n)))
    (w : T → ℤ) (hp : ∀ i, 0 < w i) (hc : NoBoundary (signedSum h w))
    (hn : LocallyPositive (signedSum h w)) : Triangulable A (2*n) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  have he := (integral_iff_locallyPositive g hc).mpr hn
  obtain ⟨D,_,hd,hD⟩ := count_dense g h hu hi w (V:=univ)
    (fun _ _ => ⟨univ,isOpen_univ,trivial,fun α _ => he α⟩)
  have hh := fun x hx => hD x ⟨hx,trivial⟩
  have ho := total_of_dense h hd hh
  have dis := disjoint_of_dense h isOpen_univ hd hp hD
  simp only [univ_inter] at dis
  intro I B hB
  refine triangulable s o h hu ?_ hi dis ho B hB
  have hw : w = fun _ => 1 := funext (weight_one_of_dense h hd hp hh)
  have hz := singularClosed hc
  rw [singularChain,signedSum,inclusion_chain,hw] at hz
  simp only [one_mul] at hz
  exact hz

end TopParameters

end ANNS.ChapterIII.IntersectionCup

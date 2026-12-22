module

public import ANNS.ChapterIII.CupPointClass
public import ANNS.ChapterIII.CupLocalSimplex

/-! # A normalized charted integral cycle by gluing over compact sets -/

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


namespace LocalChains
open ChartedSubdivision SubcomplexChains

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b) {K L : Set M}

def NormalOn (K : Set M) (z : C A (p+1)) : Prop :=
  z ∈ rel A K p ∧ ∀ x ∈ K, NormalAt g x z

theorem normal_on_unique (e : 2*n = p+1) (hk : IsCompact K)
    {z w : C A (p+1)} (hz : NormalOn g K z) (hw : NormalOn g K w) :
    z-w ∈ nullRel A K (p+1) := by
  apply detect_points b e hk
  intro x hx
  have h := singleton_subset_iff.mpr hx
  exact normal_unique g e (rel_mono h hz.1) (rel_mono h hw.1) (hz.2 x hx) (hw.2 x hx)

omit [T2Space M] in
theorem normal_on_mono (h : K ⊆ L) {z : C A (p+1)} (hz : NormalOn g L z) :
    NormalOn g K z := ⟨rel_mono h hz.1,fun x hx => hz.2 x (h hx)⟩

theorem normal_on_union (e : 2*n = p+1) (hk : IsCompact K) (hl : IsCompact L)
    {x y : C A (p+1)} (hx : NormalOn g K x) (hy : NormalOn g L y) :
    ∃ z : C A (p+1),NormalOn g (K ∪ L) z := by
  have h := normal_on_unique g e (hk.inter_right hl.isClosed)
    (normal_on_mono g inter_subset_left hx) (normal_on_mono g inter_subset_right hy)
  obtain ⟨z,hz,h₁,h₂⟩ := merge hk.isClosed hl.isClosed hx.1 hy.1 h
  refine ⟨z,hz,?_⟩
  rintro a (ha|ha)
  · exact normal_congr g e (hx.2 a ha) (null_mono (singleton_subset_iff.mpr ha) h₁)
  · exact normal_congr g e (hy.2 a ha) (null_mono (singleton_subset_iff.mpr ha) h₂)

open TopParameters

theorem local_normal (e : 2*n = p+1) (x : M) :
    ∃ U : Set M,IsOpen U ∧ x ∈ U ∧ ∃ z : C A (p+1),NormalOn g U z := by
  have h := local_simplex_within b x isOpen_univ (mem_univ _)
  rw [e] at h
  obtain ⟨s,hs,hi,ho,hx,_⟩ := h
  let U := s '' interior (simplex (p+1))
  let t := simplexOf hs
  refine ⟨U,ho,hx,generator t,?_,?_⟩
  · change ((integerComplex (Space A)).d (p+1) p).hom
      (SimplicialChains.generator (Space A) t) ∈ loc A Uᶜ p
    rw [SimplicialChains.boundary_generator]
    apply Submodule.sum_mem
    intro i _
    exact loc_zsmul _ (gen_loc (s:=(Space A).δ i t) (hs.faces_avoid hi Subset.rfl i))
  · intro y hy
    refine ⟨U,ho,hy,?_⟩
    intro α hα
    have he := Signed.integral_of_carried g hs (Or.inl rfl) hi Subset.rfl hα
    rw [one_zsmul] at he
    exact he.trans (ev_gen ((diagram A).periods (p+1) α) t).symm

/-- Compact supports carry normalized relative orientation classes. -/
theorem normal_compact (e : 2*n = p+1) (hK : IsCompact K) :
    ∃ z : C A (p+1),NormalOn g K z := by
  apply compact_patch (fun S => ∃ z : C A (p+1),NormalOn g S z) hK
  · exact ⟨0,zero_mem _,fun _ h => False.elim h⟩
  · rintro S T hS hT ⟨x,hx⟩ ⟨y,hy⟩ _
    exact normal_on_union g e hS hT hx hy
  · intro x _
    obtain ⟨U,ho,hx,z,hz⟩ := local_normal g e x
    exact ⟨U,ho,hx,fun _ _ _ h => ⟨z,normal_on_mono g h hz⟩⟩

theorem global_integral {z : C A p} (h : ∀ x : M, NormalAt g x z) (α : ScalarForm A) :
    Hodge.integral g α = valueAt ℂ z ((diagram A).periods p α) := by
  unfold NormalAt at h
  choose U ho hx hi using h
  exact Diagram.integral_of_local g (diagram A) (charted_diagram A) z U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩) hi α

theorem positive_cycle (e : 2*n = p+1) :
    ∃ z : C A (p+1), NoBoundary z ∧ ∀ α : ScalarForm A,
      Hodge.integral g α = valueAt ℂ z ((diagram A).periods (p+1) α) := by
  obtain ⟨z,hz,h⟩ := normal_compact g e isCompact_univ
  rw [rel_iff,compl_univ] at hz
  exact ⟨z,(closed_succ _).mpr (loc_empty hz),global_integral g (fun x => h x trivial)⟩

end LocalChains
end ANNS.ChapterIII.IntersectionCup

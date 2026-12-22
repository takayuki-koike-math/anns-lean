module

public import ANNS.ChapterIII.CupRelativeGlue
public import ANNS.ChapterIII.CupConvexCover
public import ANNS.ChapterIII.CupLocalSimplexInduction

/-! # Vanishing above the real dimension for arbitrary compact supports -/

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

variable [T2Space M] [CompactSpace M] {K L : Set M}

theorem compact_patch (P : Set M → Prop) (hK : IsCompact K)
    (he : P ∅)
    (hu : ∀ S T, IsCompact S → IsCompact T → P S → P T → P (S ∩ T) → P (S ∪ T))
    (hl : ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ S : Set M, IsCompact S → S ⊆ K → S ⊆ U → P S) : P K := by
  let Q : Set M → Prop := fun s => ∃ L : Set M, IsCompact L ∧ s ⊆ L ∧
    ∀ S : Set M, IsCompact S → S ⊆ K → S ⊆ L → P S
  suffices q : Q K by
    obtain ⟨L,_,h,e⟩ := q
    exact e K hK Subset.rfl h
  apply hK.induction_on (p:=Q)
  · refine ⟨∅,isCompact_empty,Subset.rfl,fun S _ _ hs => ?_⟩
    rwa [subset_empty_iff.mp hs]
  · rintro s t hst ⟨L,hL,ht,e⟩
    exact ⟨L,hL,hst.trans ht,e⟩
  · rintro s t ⟨L,hL,hs,e⟩ ⟨R,hR,ht,f⟩
    refine ⟨L ∪ R,hL.union hR,union_subset_union hs ht,?_⟩
    intro S hS hk h
    have l := hS.inter_right hL.isClosed
    have r := hS.inter_right hR.isClosed
    have E := hu _ _ l r (e _ l (inter_subset_left.trans hk) inter_subset_right)
      (f _ r (inter_subset_left.trans hk) inter_subset_right)
      (e _ (l.inter_right r.isClosed) (inter_subset_left.trans (inter_subset_left.trans hk))
        (inter_subset_left.trans inter_subset_right))
    rwa [← inter_union_distrib_left,inter_eq_self_of_subset_left h] at E
  · intro x hx
    obtain ⟨U,ho,hy,H⟩ := hl x hx
    obtain ⟨L,hL,hi,he⟩ := exists_compact_between isCompact_singleton ho
      (singleton_subset_iff.mpr hy)
    exact ⟨interior L,mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
      (hi (mem_singleton x))), L,hL,interior_subset,fun S hc hk h => H S hc hk (h.trans he)⟩

def Above (A : Atlas M) (m : ℕ) (K : Set M) : Prop :=
  ∀ q : ℕ, m ≤ q → rel A K q ≤ nullRel A K (q+1)

omit [CompactSpace M] [T2Space M] in
theorem above_empty : Above A p ∅ := by
  intro q _ z _
  apply off_null
  rw [compl_empty]
  exact loc_all _

omit [CompactSpace M] in
theorem above_union (hK : IsCompact K) (hL : IsCompact L)
    (hk : Above A p K) (hl : Above A p L) (hi : Above A p (K ∩ L)) :
    Above A p (K ∪ L) := by
  intro q hq z hz
  exact null_union hK.isClosed hL.isClosed (hi (q+1) (by omega))
    (hk q hq (rel_mono subset_union_left hz)) (hl q hq (rel_mono subset_union_right hz))

omit [CompactSpace M] [T2Space M] in
theorem fill_relative {W : Set M} (a : (line A).Display)
    (hw : W ⊆ a.base) (hc : Convex ℝ (a.e '' W)) {z : C A (p+1)}
    (hz : z ∈ loc A W (p+1)) (hd : Bounds (W ∩ Kᶜ) (d p z)) :
    z ∈ nullRel A K (p+1) := by
  obtain ⟨u,hu,e⟩ := hd
  have h : z-u ∈ loc A W (p+1) :=
    Submodule.sub_mem _ hz (mono inter_subset_left hu)
  obtain ⟨b,_,hb⟩ := convex_fill W a hw hc (z-u) h
    ((closed_succ _).mpr (by rw [map_sub,e,sub_self])) (fun ht => (Nat.succ_ne_zero _ ht).elim)
  refine null_iff.mpr ⟨b,?_⟩
  rw [show d (p+1) b = _ from hb,sub_sub_cancel]
  exact mono inter_subset_right hu

/- Finite support allows enlargement of the compact set while keeping
a given relative cycle. No deformation retraction is required. -/
omit [CompactSpace M] in
theorem enlarge {z : C A p} (h : z ∈ loc A Kᶜ p) :
    ∃ U : Set M,IsOpen U ∧ K ⊆ U ∧ z ∈ loc A Uᶜ p := by
  obtain ⟨S,hS,e,hz⟩ := compact_carrier h
  refine ⟨Sᶜ,hS.isClosed.isOpen_compl,fun _ hx hy => e hy hx,?_⟩
  rwa [compl_compl]

theorem above_compact (b : A.Pure n) (hK : IsCompact K) : Above A (2*n) K := by
  apply compact_patch (Above A (2*n)) hK above_empty (fun _ _ => above_union)
  intro x _
  obtain ⟨a,W,F,hx,ho,hw,hc,hb,hi,hF,_⟩ := local_basis b x
  refine ⟨W,ho,hx,?_⟩
  have base : ∀ S ∈ F, Above A (2*n) S := by
    intro S hs q hq z hz
    obtain ⟨hS,hsw,V,hV,hv⟩ := hF S hs
    obtain ⟨w,h₁,h₂,e⟩ := excise hS.isClosed ho hsw hz
    have hd : Bounds (W ∩ Sᶜ) (d q w) := by
      rw [hV] at h₂ ⊢
      exact vanish_cover a V hv hq _ h₂ (reduced_d w)
    have eq := Submodule.add_mem _ e (fill_relative a hw hc h₁ hd)
    rwa [sub_add_cancel] at eq
  intro S hS _ hs q hq z hz
  obtain ⟨U,hU,he,hu⟩ := enlarge (rel_iff.mp hz)
  obtain ⟨L,_,hl,e,hL⟩ := basis_induction hb hi (fun s h => (hF s h).1)
    (Above A (2*n)) above_empty base (fun _ _ => above_union) hS hs hU he
  exact null_mono hl (hL q hq (rel_mono e (rel_iff.mpr hu)))

theorem detect_points (b : A.Pure n) (e : 2*n = p) (hK : IsCompact K) {z : C A p}
    (h : ∀ x ∈ K,z ∈ nullRel A {x} p) : z ∈ nullRel A K p := by
  apply compact_patch (fun S => z ∈ nullRel A S p) hK
  · apply off_null
    rw [compl_empty]
    exact loc_all _
  · intro S T hS hT hs ht _
    exact null_union hS.isClosed hT.isClosed
      (above_compact b (hS.inter_right hT.isClosed) p e.le) hs ht
  · intro x hx
    obtain ⟨w,hw⟩ := null_iff.mp (h x hx)
    obtain ⟨U,ho,hu,he⟩ := enlarge hw
    exact ⟨U,ho,hu (mem_singleton x),fun _ _ _ hsub => null_mono hsub (null_iff.mpr ⟨w,he⟩)⟩

end LocalChains
end ANNS.ChapterIII.IntersectionCup

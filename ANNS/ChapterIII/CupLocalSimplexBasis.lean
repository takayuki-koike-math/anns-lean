module

public import ANNS.ChapterIII.CupChartedSubdivision

/-! # Compact local bases with complements covered by coordinate half-spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame

namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open ComplexGeometry.ChernProduct ComplexGeometry.Atlas.Paired
open Dolbeault.ScalarForms CurrentDR CurrentDR.Pairing

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ}

namespace LocalSimplexBasis

def coord (n : ℕ) (i : Fin (n*2)) : H n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n*2) => ℝ) i).comp
    (join n).symm.toContinuousLinearMap

/-- The coordinate functionals together with the negative of their sum. -/
def facetHeight (n : ℕ) (i : Fin (n*2+1)) : H n →L[ℝ] ℝ :=
  Fin.cases (-(∑ j,coord n j)) (coord n) i

theorem separate {z w : H n} (h : ∀ i,facetHeight n i z ≤ facetHeight n i w) : z = w := by
  have h0 : (∑ i,coord n i w) ≤ ∑ i,coord n i z := by
    simpa [facetHeight,sum_apply] using h 0
  have hi (i : Fin (n*2)) : coord n i z ≤ coord n i w := by
    simpa [facetHeight] using h i.succ
  apply (join n).symm.injective
  funext i
  change coord n i z = coord n i w
  by_contra he
  exact (not_lt_of_ge h0) (Finset.sum_lt_sum (fun j _ => hi j)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hi i) he⟩)

section Cuts
variable {I : Type} {C W : Set M} (f : I → M → ℝ)

def cut (C : Set M) (r : I → ℝ) : Set M := {y | y ∈ C ∧ ∀ i, r i ≤ f i y}

theorem cut_compact (hC : IsCompact C) (hf : ∀ i,ContinuousOn (f i) C) (r : I → ℝ) :
    IsCompact (cut f C r) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let S : Set C := ⋂ i,Set.ofPred (fun y : C => r i ≤ f i y)
  have hs : IsClosed S := isClosed_iInter fun i =>
    isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp (hf i))
  have he : cut f C r = Subtype.val '' S := by
    ext y
    constructor
    · rintro ⟨hy,hr⟩
      exact ⟨⟨y,hy⟩,mem_iInter.mpr hr,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,mem_iInter.mp hu⟩
  rw [he]
  exact hs.isCompact.image continuous_subtypeVal

theorem cut_inter (C : Set M) (r s : I → ℝ) :
    cut f C r ∩ cut f C s = cut f C (fun i => max (r i) (s i)) := by
  ext y
  exact ⟨fun h => ⟨h.1.1,fun i => max_le (h.1.2 i) (h.2.2 i)⟩,
    fun h => ⟨⟨h.1,fun i => (le_max_left _ _).trans (h.2 i)⟩,
      ⟨h.1,fun i => (le_max_right _ _).trans (h.2 i)⟩⟩⟩

theorem cut_singleton (sep : ∀ y ∈ C,∀ z ∈ C,(∀ i,f i y ≤ f i z) → y=z)
    {y : M} (hy : y ∈ C) : cut f C (fun i => f i y) = {y} := by
  ext z
  refine ⟨fun h => (sep y hy z h.1 h.2).symm,?_⟩
  rintro rfl
  exact ⟨hy,fun _ => le_rfl⟩

theorem cut_small [Fintype I] (hC : IsCompact C) (hf : ∀ i,ContinuousOn (f i) C)
    (sep : ∀ y ∈ C,∀ z ∈ C,(∀ i,f i y ≤ f i z) → y=z)
    (ho : IsOpen W) (hw : W ⊆ C) (y : M) (hy : y ∈ W) :
    ∃ r : I → ℝ, y ∈ interior (cut f C r) ∧ cut f C r ⊆ W := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let S : Set (ℝ × C) := (fun p => (p.2 : M)) ⁻¹' W ∪
    ⋃ i,Set.ofPred (fun p : ℝ × C => f i p.2 < f i y - p.1)
  have hs : IsOpen S := (ho.preimage (continuous_subtypeVal.comp continuous_snd)).union
    (isOpen_iUnion fun i => isOpen_lt
      ((continuousOn_iff_continuous_domRestrict.mp (hf i)).comp continuous_snd)
      (continuous_const.sub continuous_fst))
  have h0 : ({0} : Set ℝ) ×ˢ (univ : Set C) ⊆ S := by
    rintro ⟨u,z⟩ ⟨hu,_⟩
    have he : u = 0 := hu
    subst u
    by_cases hz : (z : M) ∈ W
    · exact Or.inl hz
    right
    apply mem_iUnion.mpr
    by_contra hn
    rw [not_exists] at hn
    apply hz
    have hzy := sep y (hw hy) z z.property (fun i => by
      have h : ¬ f i z < f i y - 0 := hn i
      simpa using le_of_not_gt h)
    exact hzy ▸ hy
  obtain ⟨U,V,hU,_,hu,hv,hs'⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hs h0
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton 0)))
  obtain ⟨t,ht,htε⟩ := exists_between hε
  have htU := hεU (show t ∈ Metric.ball 0 ε by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht])
  refine ⟨fun i => f i y - t,?_,?_⟩
  · let T := ⋂ i,W ∩ (f i ⁻¹' Ioi (f i y - t))
    have hT : IsOpen T := isOpen_iInter_of_finite fun i =>
      ((hf i).mono hw).isOpen_inter_preimage ho isOpen_Ioi
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((ho.inter hT).mem_nhds ⟨hy,mem_iInter.mpr (fun _ => ⟨hy,sub_lt_self _ ht⟩)⟩) ?_)
    exact fun z hz => ⟨hw hz.1,fun i => le_of_lt (mem_iInter.mp hz.2 i).2⟩
  · rintro z ⟨hz,hr⟩
    have h : (t,(⟨z,hz⟩ : C)) ∈ S := hs' ⟨htU,hv (mem_univ _)⟩
    rcases h with h|h
    · exact h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ((hr i).not_gt hi).elim

end Cuts

theorem convex_slice {a : (line A).Display} {W : Set M} (hw : Convex ℝ (a.e '' W))
    (l : H a.dim →L[ℝ] ℝ) (r : ℝ) :
    Convex ℝ (a.e '' (W ∩ (l ∘ a.e) ⁻¹' Iio r)) := by
  have he : a.e '' (W ∩ (l ∘ a.e) ⁻¹' Iio r) = a.e '' W ∩ l ⁻¹' Iio r := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hl⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hl⟩
    · rintro ⟨⟨x,hx,rfl⟩,hl⟩
      exact ⟨x,⟨hx,hl⟩,rfl⟩
  rw [he]
  apply hw.inter
  intro z hz w hw c d hc hd hcd
  change l (c • z + d • w) ∈ Iio r
  rw [map_add,map_smul,map_smul]
  exact (convex_Iio r) (show l z ∈ Iio r from hz) (show l w ∈ Iio r from hw) hc hd hcd

theorem chart_ball [T2Space M] [CompactSpace M] (a : (line A).Display) (x : M)
    (hx : x ∈ a.base) : ∃ (W C : Set M), x ∈ W ∧ IsOpen W ∧ W ⊆ C ∧ IsCompact C ∧
      C ⊆ a.base ∧ Convex ℝ (a.e '' W) := by
  obtain ⟨C,hxC,hc,hsub⟩ := exists_mem_nhds_isClosed_subset (a.base.isOpen.mem_nhds hx)
  let D := a.e.target ∩ a.e.symm ⁻¹' interior C
  have hD : IsOpen D := a.e.symm.isOpen_inter_preimage isOpen_interior
  have hxD : a.e x ∈ D := by
    refine ⟨a.e.map_source (a.source hx),?_⟩
    change a.e.symm (a.e x) ∈ interior C
    rw [a.e.left_inv (a.source hx)]
    exact mem_interior_iff_mem_nhds.mpr hxC
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hxD)
  let W := a.e.source ∩ a.e ⁻¹' Metric.ball (a.e x) ε
  refine ⟨W,C,⟨a.source hx,Metric.mem_ball_self hε⟩,a.e.isOpen_inter_preimage Metric.isOpen_ball,
    ?_,hc.isCompact,hsub,?_⟩
  · intro y hy
    have h : a.e.symm (a.e y) ∈ interior C := (hball hy.2).2
    rw [a.e.left_inv hy.1] at h
    exact interior_subset h
  · have he : a.e '' W = Metric.ball (a.e x) ε := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy.2
      · intro hz
        have ht := (hball hz).1
        exact ⟨a.e.symm z,⟨a.e.map_target ht,show a.e (a.e.symm z) ∈ Metric.ball (a.e x) ε by
          rwa [a.e.right_inv ht]⟩,a.e.right_inv ht⟩
    rw [he]
    exact convex_ball _ _

/-- Thicken a compact subset in an arbitrary prescribed open neighborhood
by finitely many members of a compact local basis. -/
theorem finite_cover {W D U : Set M} {F : Set (Set M)}
    (hF : ∀ y ∈ W, ∀ O : Set M, IsOpen O → y ∈ O → ∃ K ∈ F, y ∈ interior K ∧ K ⊆ O)
    (hD : IsCompact D) (hw : D ⊆ W) (ho : IsOpen U) (hu : D ⊆ U) :
    ∃ G : Finset (Set M), (∀ K ∈ G, K ∈ F) ∧ D ⊆ ⋃ K ∈ G,interior K ∧
      (⋃ K ∈ G,K) ⊆ U := by
  let J := {K : Set M // K ∈ F ∧ K ⊆ U}
  let B : J → Set M := fun j => interior j.val
  have hcov : D ⊆ ⋃ j,B j := by
    intro y hy
    obtain ⟨K,hk,h,hsub⟩ := hF y (hw hy) U ho (hu hy)
    exact mem_iUnion.mpr ⟨⟨K,hk,hsub⟩,h⟩
  obtain ⟨G,hG⟩ := hD.elim_finite_subcover B (fun _ => isOpen_interior) hcov
  refine ⟨G.image Subtype.val,?_,?_,?_⟩
  · intro K hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact i.property.1
  · intro y hy
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hG hy)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,he⟩
  · intro y hy
    obtain ⟨K,hk,he⟩ := mem_iUnion₂.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact i.property.2 he

end LocalSimplexBasis

open LocalSimplexBasis

/-- Compact local basis closed under binary intersection. Empty intersections
and singletons are allowed. Each relative complement has a convex open cover
with only one element per facet of a standard real simplex. -/
theorem local_basis [T2Space M] [CompactSpace M] (b : A.Pure n) (x : M) :
    ∃ (a : (line A).Display) (W : Set M) (F : Set (Set M)), x ∈ W ∧ IsOpen W ∧
      W ⊆ a.base ∧ Convex ℝ (a.e '' W) ∧
      (∀ y ∈ W, ∀ U : Set M, IsOpen U → y ∈ U → ∃ K ∈ F, y ∈ interior K ∧ K ⊆ U) ∧
      (∀ K ∈ F, ∀ L ∈ F, K ∩ L ∈ F) ∧
      (∀ K ∈ F, IsCompact K ∧ K ⊆ W ∧ ∃ V : Fin (2*n+1) → Set M,
        W ∩ Kᶜ = ⋃ i,V i ∧ ∀ i, IsOpen (V i) ∧ V i ⊆ a.base ∧ Convex ℝ (a.e '' V i)) ∧
      (∀ y ∈ W, {y} ∈ F) := by
  obtain ⟨a,hx⟩ := (line A).displays_cover x
  obtain ⟨W,C,hy,ho,hw,hC,hsub,hconv⟩ := chart_ball a x hx
  have hn : a.dim = n := (Atlas.dim_eq a.admitted (a.source hx)).symm.trans (b _)
  let I := Fin (a.dim*2+1)
  let f : I → M → ℝ := fun i => facetHeight a.dim i ∘ a.e
  have hf (i : I) : ContinuousOn (f i) C :=
    (facetHeight a.dim i).continuous.comp_continuousOn
      (a.e.continuousOn.mono (fun _ h => a.source (hsub h)))
  have sep : ∀ y ∈ C,∀ z ∈ C,(∀ i,f i y ≤ f i z) → y=z := by
    intro y hu z hv h
    exact a.e.injOn (a.source (hsub hu)) (a.source (hsub hv)) (separate h)
  let F : Set (Set M) := {K | K ⊆ W ∧ ∃ r : I → ℝ, K = cut f C r}
  refine ⟨a,W,F,hy,ho,hw.trans hsub,hconv,?_,?_,?_,?_⟩
  · intro y h U hu hU
    obtain ⟨r,hi,hr⟩ := cut_small f hC hf sep (ho.inter hu) (inter_subset_left.trans hw)
      y ⟨h,hU⟩
    exact ⟨_,⟨hr.trans inter_subset_left,r,rfl⟩,hi,hr.trans inter_subset_right⟩
  · rintro K ⟨hk,r,rfl⟩ L ⟨_,s,rfl⟩
    exact ⟨inter_subset_left.trans hk,_,cut_inter f C r s⟩
  · rintro K ⟨hk,r,rfl⟩
    refine ⟨cut_compact f hC hf r,hk,?_⟩
    rw [show 2*n = a.dim*2 by rw [hn,Nat.mul_comm]]
    let V : I → Set M := fun i => W ∩ f i ⁻¹' Iio (r i)
    refine ⟨V,?_,fun i => ⟨((hf i).mono hw).isOpen_inter_preimage ho isOpen_Iio,
      inter_subset_left.trans (hw.trans hsub),convex_slice hconv _ _⟩⟩
    ext z
    constructor
    · rintro ⟨hz,he⟩
      apply mem_iUnion.mpr
      by_contra h
      apply he
      exact ⟨hw hz,fun i => le_of_not_gt (fun hl => h ⟨i,hz,hl⟩)⟩
    · intro h
      obtain ⟨i,hi,hl⟩ := mem_iUnion.mp h
      exact ⟨hi,fun he => (he.2 i).not_gt hl⟩
  · intro y h
    exact ⟨singleton_subset_iff.mpr h,_,(cut_singleton f sep (hw h)).symm⟩

end ANNS.ChapterIII.IntersectionCup

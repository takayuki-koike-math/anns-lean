module

public import ANNS.ChapterII.CechLimitModel
public import Mathlib.Analysis.Convex.Join

/-! # ANNS II.3.118. Extend an absolutely convex neighborhood across a linear embedding. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u v
variable {A : Type u} {B : Type v} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (f : A →ₗ[ℝ] B) {U : Set A} {V : Set B}


theorem balanced_image (h : Balanced ℝ U) : Balanced ℝ (f '' U) := by
  rintro c hc _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨c • x,h c hc ⟨x,hx,rfl⟩,map_smul f c x⟩

theorem hull_preimage (hf : Injective f) (hu : Convex ℝ U) (hv : Convex ℝ V)
    (hne : U.Nonempty) (hne' : V.Nonempty) (h : f ⁻¹' V ⊆ U) :
    f ⁻¹' convexHull ℝ (f '' U ∪ V) = U := by
  refine Subset.antisymm ?_ (fun x hx ↦ subset_convexHull ℝ _ (.inl ⟨x,hx,rfl⟩))
  intro x hx
  rw [(hu.linear_image f).convexHull_union hv (hne.image f) hne'] at hx
  obtain ⟨_,⟨u,hu',rfl⟩,y,hy,a,b,ha,hb,hab,e⟩ := mem_convexJoin.mp hx
  by_cases h0 : b = 0
  · rw [h0,add_zero] at hab
    rw [hab,h0,one_smul,zero_smul,add_zero] at e
    exact hf e ▸ hu'
  · have he : b • y ∈ f.range := by
      rw [show b • y = f x - a • f u from by rw [← e,add_sub_cancel_left]]
      exact f.range.sub_mem (f.mem_range_self _) (f.range.smul_mem _ (f.mem_range_self _))
    have hy' : y ∈ f.range := (f.range.smul_mem_iff h0).mp he
    obtain ⟨v,rfl⟩ := hy'
    have e' : a • u + b • v = x := hf (by rw [map_add,map_smul,map_smul,e])
    exact e' ▸ hu hu' (h hy) ha hb hab

theorem extend_nhds [TopologicalSpace A] [TopologicalSpace B]
    [LocallyConvexSpace ℝ B] [ContinuousSMul ℝ B]
    (hf : IsEmbedding f) (hu : U ∈ 𝓝 0) (hc : AbsConvex ℝ U) :
    ∃ V : Set B, V ∈ 𝓝 0 ∧ AbsConvex ℝ V ∧ f ⁻¹' V = U := by
  rw [hf.isInducing.nhds_eq_comap,map_zero] at hu
  obtain ⟨W,hw,hs⟩ := Filter.mem_comap.mp hu
  obtain ⟨V,⟨hv,hc'⟩,hvw⟩ := (nhds_hasBasis_absConvex ℝ B).mem_iff.mp hw
  have h : f ⁻¹' V ⊆ U := (preimage_mono hvw).trans hs
  have h₀ : 0 ∈ U := h (by rw [mem_preimage,map_zero]; exact mem_of_mem_nhds hv)
  refine ⟨convexHull ℝ (f '' U ∪ V),mem_of_superset hv
    (subset_union_right.trans (subset_convexHull ℝ _)),?_,?_⟩
  · exact ⟨((balanced_image f hc.1).union hc'.1).convexHull,convex_convexHull _ _⟩
  · exact hull_preimage f hf.injective hc.2 hc'.2 ⟨_,h₀⟩
      ⟨_,mem_of_mem_nhds hv⟩ h

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

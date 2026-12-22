module

public import ANNS.ChapterIII.WeierstrassTracked

/-! # Preserving auxiliary coordinates through subdivision and affine arrangements -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X E ι J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Triangulation X ι} {V : Triangulation X (Finset ι)} {e : X → E}

theorem support_subset {x : X} {s t : Finset ι} (hx : x ∈ core T s)
    (h : Carried (T.homeomorph x).val t) : t ⊆ s :=
  fun i hi => by_contra fun he => (h.2 i hi).ne' (hx i he)

theorem Tracked.subdivision (ht : Tracked T e) (hv : Nested.Subdivides T V) :
    Tracked V e := by
  intro D G _ _ _ _ _ d p hp h
  obtain ⟨s,hs⟩ := core_of_image V hp
  let t := s.biUnion id
  let A : (↥s → ℝ) →L[ℝ] (↥t → ℝ) := ContinuousLinearMap.pi
    (fun i => level s (fun j => barycenter j i.val))
  have eq (x : X) (hx : x ∈ core V s) : Nested.mean s (V.homeomorph x).val = (T.homeomorph x).val := by
    obtain ⟨u,_,hu⟩ := exists_face (V.homeomorph x).property
    exact (Nested.mean_subset (support_subset hx hu) hu.1.2.1).symm.trans (hv x u hu).2
  have sub : core V s ⊆ core T t := by
    intro x hx i hi
    rw [← eq x hx]
    exact Nested.mean_zero (fun j hj => Finset.subset_biUnion_of_mem id hj) hi
  refine known_weights hs hp (ht.coords_known hp h t) ?_ A ?_
  · intro x hx y hy he
    have he' : (⟨x,sub hx⟩ : core T t) = ⟨y,sub hy⟩ := (core_embedding T t).injective he
    exact congrArg Subtype.val he'
  intro x hx
  funext i
  change level s (fun j => barycenter j i.val) (coords V s x) = (T.homeomorph x).val i.val
  rw [← eq x hx,level_apply,Nested.mean,
    ← Finset.sum_coe_sort s (fun j => (V.homeomorph x).val j * barycenter j i.val)]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact mul_comm _ _

open Walls

theorem tracked_fits [FiniteDimensional ℝ E] {A : Walls E J} {R : Triangulation E A.Label}
    (h : A.Fits R) : Tracked R id := by
  intro D G _ _ _ _ _ d p hp hd
  obtain ⟨s,hs⟩ := core_of_image R hp
  let L : (↥s → ℝ) →L[ℝ] E :=
    ∑ i : ↥s, (ContinuousLinearMap.proj i : (↥s → ℝ) →L[ℝ] ℝ).smulRight (center i.val)
  refine known_weights hs hp hd Function.injective_id.injOn L ?_
  intro x hx
  obtain ⟨u,_,hu⟩ := exists_face (R.homeomorph x).property
  have he := (value_subset (support_subset hx hu) hu.1.2.1).symm.trans (h x u hu).2
  change L (coords R s x) = x
  refine Eq.trans ?_ he
  rw [value,← Finset.sum_coe_sort]
  simp [L,coords]

theorem tracked_affine_signs [FiniteDimensional ℝ E]
    {f : J → E →L[ℝ] ℝ} {b : J → ℝ} (hf : LocallyFinite (fun i => {x | f i x + b i = 0})) :
    ∃ κ : Type, ∃ R : Triangulation E κ, Tracked R id ∧
      ∀ {x y}, Shared R x y → SameSigns f b x y := by
  let a := (Module.finBasis ℝ E).equivFunL
  obtain ⟨R,hr⟩ := (Walls.grid_regular a (Walls.both_finite hf)).triangulate
  exact ⟨_,R,tracked_fits hr,fun he => Walls.same (hr.shared he)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift

module

public import ANNS.ChapterIII.CupRadialSimplex

/-! # Interior disjointness and covering of barycentric cones -/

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
namespace GeometricIteration
open SubdivisionUniversal
open Matrix
open scoped Matrix
variable {p : ℕ}

variable (L : Tiling p)

theorem unique_min (i : Fin (p+2)) (j : L.J) {x : ModelSpace (p+1)}
    (hx : x ∈ interior (simplex (p+1))) (k : Fin (p+2)) (hk : k ≠ i) :
    barycentric (p+1) (param (cone i (L.v j)) x) i <
      barycentric (p+1) (param (cone i (L.v j)) x) k := by
  obtain ⟨t,y,ht,hl,hy,rfl⟩ := ray_inside hx
  induction k using i.succAboveCases with
  | x => exact (hk rfl).elim
  | p k =>
    rw [cone_at i _ ht.le hl.le (interior_subset hy),
      cone_other i _ ht.le hl.le (interior_subset hy)]
    exact lt_add_of_pos_right _ (mul_pos ht (inside_pos (L.inside j hy) _))

theorem cone_disjoint : Pairwise fun a b : Fin (p+2) × L.J =>
    Disjoint (param (cone a.1 (L.v a.2)) '' interior (simplex (p+1)))
      (param (cone b.1 (L.v b.2)) '' interior (simplex (p+1))) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change param (cone k (L.v l)) y = param (cone i (L.v j)) x at he
  by_cases hik : i = k
  · subst k
    obtain ⟨t,u,ht,ht',hu,rfl⟩ := ray_inside hx
    obtain ⟨s,v,hs,hs',hv,rfl⟩ := ray_inside hy
    have hz := congrArg (fun z => barycentric (p+1) z i) he
    change barycentric _ (param (cone i (L.v l)) (ray s v)) i =
      barycentric _ (param (cone i (L.v j)) (ray t u)) i at hz
    rw [cone_at i _ hs.le hs'.le (interior_subset hv),
      cone_at i _ ht.le ht'.le (interior_subset hu)] at hz
    have hst : s = t := by linarith [mul_right_cancel₀ (mass_pos _).ne' hz]
    subst s
    have heq : param (L.v l) v = param (L.v j) u := by
      apply barycentric_injective
      funext a
      have hh := congrArg (fun z => barycentric (p+1) z (i.succAbove a)) he
      change barycentric _ (param (cone i (L.v l)) (ray t v)) (i.succAbove a) =
        barycentric _ (param (cone i (L.v j)) (ray t u)) (i.succAbove a) at hh
      rw [cone_other i _ ht.le ht'.le (interior_subset hv),
        cone_other i _ ht.le ht'.le (interior_subset hu)] at hh
      exact mul_left_cancel₀ ht.ne' (add_left_cancel hh)
    have hjl : j ≠ l := fun e => h (Prod.ext rfl e)
    exact Set.disjoint_left.mp (L.disj hjl) ⟨_,hu,rfl⟩ ⟨_,hv,heq⟩
  · have hh := unique_min L k l hy i hik
    rw [he] at hh
    exact (unique_min L i j hx k (Ne.symm hik)).not_ge hh.le

/-- Rescale the non-minimal coordinates. At the apex any base point works. -/
theorem decompose (x : ModelSpace (p+1)) (hx : x ∈ simplex (p+1)) :
    ∃ (i : Fin (p+2)) (t : ℝ) (z : ModelSpace p), 0 ≤ t ∧ t ≤ 1 ∧ z ∈ simplex p ∧
      barycentric (p+1) x i = (1-t)*mass (p+1) ∧
      ∀ k,barycentric (p+1) x (i.succAbove k) =
        (1-t)*mass (p+1) + t * barycentric p z k := by
  let a := barycentric (p+1) x
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b := fun k => a (i.succAbove k) - a i
  have hb (k) : 0 ≤ b k := sub_nonneg.mpr (hi _ (Finset.mem_univ _))
  let t := ∑ k,b k
  have he : t = 1-((↑(p+1):ℝ)+1)*a i := by
    have h : ∑ k,a k = 1 := barycentric_sum _ _
    rw [Fin.sum_univ_succAbove _ i] at h
    unfold t b
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => hb _
  have hu : t ≤ 1 := he.le.trans
    (sub_le_self _ (mul_nonneg (by positivity) (nonneg hx i)))
  have hm : a i = (1-t)*mass (p+1) := by
    rw [he,sub_sub_cancel,mass,mul_comm _ (a i),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  by_cases hz : t = 0
  · let z := SimplexCurrents.vertex p 0
    refine ⟨i,t,z,ht,hu,z.property,hm,fun k => ?_⟩
    have hh : b k = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp hz k
      (Finset.mem_univ _)
    rw [← hm,hz,zero_mul,add_zero]
    exact sub_eq_zero.mp hh
  · obtain ⟨z,hz',heq⟩ := of_weights (fun j => b j / t)
      (fun j => div_nonneg (hb j) ht) (by rw [← Finset.sum_div]; exact div_self hz)
    refine ⟨i,t,z,ht,hu,hz',hm,fun k => ?_⟩
    rw [← hm,heq,mul_div_cancel₀ _ hz]
    unfold b
    exact (add_sub_cancel _ _).symm

theorem cone_total :
    (⋃ a : Fin (p+2) × L.J, param (cone a.1 (L.v a.2)) '' simplex (p+1)) =
      simplex (p+1) := by
  apply le_antisymm
  · exact iUnion_subset fun _ => (param_mem _).image_subset
  · intro x hx
    obtain ⟨i,t,z,ht,hl,hz,hi,hk⟩ := decompose x hx
    rw [← L.total] at hz
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨(i,j),ray t y,ray_mem ht hl hy,?_⟩
    apply barycentric_injective
    funext k
    induction k using i.succAboveCases with
    | x => exact (cone_at i (L.v j) ht hl hy).trans hi.symm
    | p k => exact (cone_other i (L.v j) ht hl hy k).trans (hk k).symm

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup

module

public import ANNS.ChapterI.SmoothSingularRelativeComparison
public import ANNS.ChapterI.SmoothSingularEmptyComparison

/-! # Actual smooth/ordinary comparison on every open normed-space domain

All contained positive-radius balls form an explicit open cover. Its
finite intersections are convex, including the empty case. The proved
relative subdivision and local-to-global criterion give the actual
cohomology restriction isomorphism in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial

namespace ANNS.OpenBallCover
open NativeCechForms

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Opens E)

def Index := {z : E × ℝ // 0<z.2 ∧ Metric.ball z.1 z.2 ⊆ W}

def cover (i : Index W) : Opens E := ⟨Metric.ball i.val.1 i.val.2,Metric.isOpen_ball⟩

omit [NormedSpace ℝ E] in
theorem cover_subset (i : Index W) : (cover W i : Set E) ⊆ W := i.property.2

omit [NormedSpace ℝ E] in
theorem covers (x : E) (hx : x ∈ W) : ∃ i,x ∈ cover W i := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp W.isOpen x hx
  exact ⟨⟨(x,r),hr,hball⟩,Metric.mem_ball_self hr⟩

theorem intersection_convex (p : ℕ) (t : Fin (p+1) → Index W) :
    Convex ℝ (intersection (cover W) t : Set E) := by
  have he : (intersection (cover W) t : Set E)=⋂ i,(cover W (t i) : Set E) := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [he]
  exact convex_iInter (fun i ↦ convex_ball (t i).val.1 (t i).val.2)

end ANNS.OpenBallCover

namespace ANNS.SmoothSingular
open SimplicialCochains

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Opens E)

theorem euclidean_open_ordinary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set E)) q) :=
  ordinary_comparison_of_relative_cover E E W (OpenBallCover.cover W)
    (OpenBallCover.cover_subset W) (OpenBallCover.covers W)
    (fun p t k ↦ convex_ordinary_restriction_bijective_all _ (OpenBallCover.intersection_convex W p t) ℂ k) q

def euclideanOpenOrdinaryEquiv (q : ℕ) :
    Cohomology (SmallSingular.inSubset E (W : Set E) : SSet) ℂ q ≃ₗ[ℂ]
      Cohomology (subsetSimplicial E E (W : Set E)) ℂ q :=
  LinearEquiv.ofBijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set E)) q)
    (euclidean_open_ordinary_restriction_bijective W q)

theorem euclideanOpenOrdinaryEquiv_apply (q : ℕ)
    (x : Cohomology (SmallSingular.inSubset E (W : Set E) : SSet) ℂ q) :
    euclideanOpenOrdinaryEquiv W q x=cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set E)) q x := rfl

end ANNS.SmoothSingular

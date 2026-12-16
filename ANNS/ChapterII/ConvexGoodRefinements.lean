module

public import ANNS.ChapterII.TopologicalComparisonGlobal
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # II.3.81. Good refinements in real normed spaces

For an open embedding into a normed space we refine any cover by the pullbacks
of open balls. Their images are the whole balls, so every nonempty finite
intersection contracts. The construction allows empty domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem good_of_convex_image (hf : Topology.IsEmbedding f)
    (hc : ∀ i, Convex ℝ (f '' sets U i)) : Good U := by
  intro m t ht
  have he : Convex ℝ (f '' ⋂ i, sets U (t i)) := by
    rw [hf.injective.injOn.image_iInter_eq]
    exact convex_iInter (fun i ↦ hc (t i))
  let := he.contractibleSpace (ht.image f)
  exact (hf.homeomorphImage _).contractibleSpace

theorem ball_refinement (hf : Topology.IsOpenEmbedding f) (D : Cover X) :
    ∃ (V : X → Opens X) (r : X → ℝ), (∀ x, 0 < r x) ∧
      (∀ x, f '' sets V x = Metric.ball (f x) (r x)) ∧
      iSup V = ⊤ ∧ Good V ∧ Nonempty (Refinement D.family V) := by
  classical
  have hx (x : X) : ∃ (i : D.members) (δ : ℝ), 0 < δ ∧
      Metric.ball (f x) δ ⊆ f '' sets D.family i := by
    obtain ⟨A,ha,h⟩ := D.covers x
    exact ⟨⟨A,ha⟩,Metric.isOpen_iff.mp (hf.isOpenMap _ A.isOpen) _ ⟨x,h,rfl⟩⟩
  choose i r hr hi using hx
  let V : X → Opens X := fun x ↦
    ⟨f ⁻¹' Metric.ball (f x) (r x),Metric.isOpen_ball.preimage hf.continuous⟩
  have he (x : X) : f '' sets V x = Metric.ball (f x) (r x) :=
    Set.image_preimage_eq_of_subset ((hi x).trans (Set.image_subset_range _ _))
  refine ⟨V,r,hr,he,?_,good_of_convex_image hf.isEmbedding ?_,⟨⟨i,?_⟩⟩⟩
  · exact top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,Metric.mem_ball_self (hr x)⟩
  · intro x
    rw [he]
    exact convex_ball _ _
  · intro x y hy
    obtain ⟨z,hz,e⟩ := hi x hy
    exact hf.injective e ▸ hz

theorem goodRefinements_of_openEmbedding (hf : Topology.IsOpenEmbedding f) :
    GoodRefinements X := by
  intro D
  obtain ⟨V,_,_,_,hv,hg,hr⟩ := ball_refinement hf D
  exact ⟨X,V,hv,hg,hr⟩

theorem goodRefinements_of_open {A : Set E} (ha : IsOpen A) :
    GoodRefinements (TopCat.of A) :=
  goodRefinements_of_openEmbedding (X := TopCat.of A) ha.isOpenEmbedding_subtypeVal

theorem goodRefinements_of_opens (A : Opens E) :
    GoodRefinements (TopCat.of A) := goodRefinements_of_open A.isOpen

theorem goodRefinements_of_normed (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    GoodRefinements (TopCat.of B) :=
  goodRefinements_of_openEmbedding (X := TopCat.of B) (f := @id B) .id

end ANNS.ChapterII.OrderedCech.TopologicalComparison

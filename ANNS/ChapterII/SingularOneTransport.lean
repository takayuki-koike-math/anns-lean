module

public import ANNS.ChapterII.SingularOneLoop
public import ANNS.ChapterII.GoodDegreeClassification
public import ANNS.ChapterII.FlatChernPull

/-! # ANNS II.3.85. No good cover is needed to evaluate the original transition class. The sign agrees with inverse endpoint transport. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (h : c.IsFlat)


open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

def transitionClass : SingularCohomology X (Additive G) 1 :=
  SingularEdge.comparison X (Additive G) 1 (cech c h)

theorem transitionClass_cover :
    transitionClass c h =
      SingularEdge.toSingular (full c) (Additive G) 1
        (cl (edges c h) (FlatClass.closed c h)) :=
  SingularEdge.comparison_leg (full c) _

theorem transitionClass_pull {Y : TopCat.{0}} (f : Y ⟶ X) :
    transitionClass (c.pullback f.hom) (c.pullback_isFlat f.hom h) =
      singularPullback (Additive G) f.hom 1 (transitionClass c h) := by
  rw [transitionClass,← ContinuousAtlas.pull_flat,SingularEdge.natural]
  rfl

theorem monodromy {F : Type} [MulAction G F] [FaithfulSMul G F]
    {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x) :
    (loopValue γ (Additive G) (transitionClass c h)).toMul =
      (c.flatMonodromy (F := F) h i hi (Flat.classOf γ))⁻¹ := by
  obtain ⟨a,ha⟩ := representative (transitionClass c h)
  obtain ⟨n,t,j,_,h₀,h₁,ht,hj,hj',hs,hs'⟩ :=
    ANNS.PathSubdivision.loop_subdivision c.U c.isOpen_U c.cover i hi γ
  have H (k) (hk : k ≤ n) : Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (family c (j k)) := by
    rcases hk.eq_or_lt with rfl | hl
    · exact hs'
    · exact fun z hz ↦ hs k hl ⟨hz.1,hz.2.trans (ht (k+1) hl).le⟩
  have ht' := fun k hk ↦ (ht k hk).le
  have he := path_sum (edges c h) a t j (full c) (FlatClass.closed c h)
    ((transitionClass_cover c h).symm.trans ha.symm) γ n h₀ h₁ (hj.trans hj'.symm) ht' H
  rw [← ha,loopValue_class,he]
  exact (edge_products c h j (fun k ↦ γ (t k)) n (by
    intro k hk
    exact ⟨H k hk.le ⟨ht' k hk.le,le_rfl⟩,H (k+1) hk ⟨le_rfl,ht' _ hk⟩⟩)).trans
      (remark_3_85_inverse c h (F := F) i hi γ n t j h₀ h₁ hj hj' ht' H)

end ANNS.ChapterII.Transition.FlatClass

module

public import ANNS.ChapterII.FaceNeighborhoodFlat
public import ANNS.ChapterII.FlatExtensionLines

/-! # ANNS II.3.117. A single cofinal neighborhood works simultaneously for all bundles and for uniqueness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass.Extension

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open FaceNeighborhood Topology
open scoped Classical
variable {X : TopCat.{0}} {ι G F : Type} [CommGroup G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F]
    {Z : Set X} {N : Opens X} (r : StrongRetraction Z N)

variable (T : Triangulation X ι) (h : IsSubcomplex T Z)
open scoped ANNS.CousinData.Flat

def UniqueOn (Z : Set X) (N : Opens X) (G F : Type)
    [CommGroup G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F]
    [FaithfulSMul G F] [ContinuousSMul G F] : Prop :=
  ∃ h : Z ⊆ N, ∀ L : Presented (TopCat.of Z) G F,
    ∃ P : Presented (TopCat.of N) G F, (restrict P h).Isomorphic L ∧
      ∀ Q : Presented (TopCat.of N) G F, (restrict Q h).Isomorphic L → Q.Isomorphic P

include r in
theorem unique_of_retraction [IsTopologicalGroup G] (v : F)
    (hv : Function.Injective (fun g : G ↦ g • v)) : UniqueOn Z N G F :=
  ⟨r.subset,fun L ↦ ⟨byRetraction r.retract L,extends_on r L,fun P ↦ unique_on r v hv L P⟩⟩

include h in
theorem example_3_117_cofinal {W : Set X} (hw : W ∈ 𝓝ˢ Z) :
    ∃ N : Opens X, (N : Set X) ⊆ W ∧ Nonempty (StrongRetraction Z N) ∧
      UniqueOn Z N Circle ℂ ∧ UniqueOn Z N ℂˣ ℂ ∧
      ∀ G : Subgroup ℂˣ, UniqueOn Z N G ℂ := by
  obtain ⟨N,hn,⟨s⟩⟩ := subcomplex_retraction T h hw
  refine ⟨N,hn,⟨s⟩,unique_of_retraction s (1:ℂ) ?_,
    unique_of_retraction s (1:ℂ) ?_,fun G ↦ unique_of_retraction s (1:ℂ) ?_⟩
  · intro a b e
    apply Subtype.ext
    change (a : ℂ) * 1 = (b : ℂ) * 1 at e
    simpa only [mul_one] using e
  · intro a b e
    apply Units.ext
    change (a : ℂ) * 1 = (b : ℂ) * 1 at e
    simpa only [mul_one] using e
  · intro a b e
    apply Subtype.ext
    apply Units.ext
    change (a.val : ℂ) * 1 = (b.val : ℂ) * 1 at e
    simpa only [mul_one] using e

end ANNS.ChapterII.Transition.FlatClass.Extension

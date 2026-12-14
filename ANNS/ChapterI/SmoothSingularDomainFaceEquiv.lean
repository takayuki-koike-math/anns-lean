module

public import ANNS.ChapterI.SingularDomainFaceEquiv
public import ANNS.ChapterI.SmoothSingularPostcompose

/-! # Actual smooth singular simplices under open-domain diffeomorphisms

The constructed degreewise equivalence commutes with every actual face.
Its underlying ordinary simplex is exactly the ordinary postcomposition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory TopologicalSpace Set Convexity
open scoped Simplicial Manifold ContDiff

namespace ANNS.SmoothSingularDomains
open SmoothSingular SimplicialCochains

universe u v w z
variable {E : Type w} {M : Type u} {E' : Type z} {N : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (W : Opens M) (V : Opens N) (f : M → N)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ f W) (hm : MapsTo f W V)

def mapSimplex (n : ℕ) (s : (subsetSimplicial E M (W : Set M)) _⦋n⦌) :
    (subsetSimplicial E' N (V : Set N)) _⦋n⦌ :=
  toSubset (postcomposeOn W f hf (simplexOfSubset s) (simplexOfSubset_mem s))
    (fun x ↦ hm (simplexOfSubset_mem s x))

theorem mapSimplex_apply (n : ℕ) (s : (subsetSimplicial E M (W : Set M)) _⦋n⦌)
    (x : StdSimplex ℝ (Fin (n+1))) :
    (mapSimplex W V f hf hm n s).val.val.down.hom (ULift.up x)=f (s.val.val.down.hom (ULift.up x)) := by
  change f ((simplexOfSubset s).val (SimplexCurrents.fromStandard n x))=f (s.val.val.down.hom (ULift.up x))
  rw [← ordinary_simplexOfSubset s]
  rfl

theorem mapSimplex_underlying (n : ℕ) (s : (subsetSimplicial E M (W : Set M)) _⦋n⦌) :
    (ordinarySubsetMap (E := E') (V : Set N)).app _ (mapSimplex W V f hf hm n s)=
      SingularDomains.mapSimplex W V f hf.continuousOn hm n
        ((ordinarySubsetMap (E := E) (W : Set M)).app _ s) := by
  apply Subtype.ext
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact mapSimplex_apply W V f hf hm n s x.down

theorem mapSimplex_face (n : ℕ) (i : Fin (n+2)) (s : (subsetSimplicial E M (W : Set M)) _⦋n+1⦌) :
    mapSimplex W V f hf hm n ((subsetSimplicial E M (W : Set M)).δ i s)=
      (subsetSimplicial E' N (V : Set N)).δ i (mapSimplex W V f hf hm (n+1) s) := by
  apply subset_ext
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change (mapSimplex W V f hf hm n ((subsetSimplicial E M (W : Set M)).δ i s)).val.val.down.hom (ULift.up x.down)=
    (mapSimplex W V f hf hm (n+1) s).val.val.down.hom (ULift.up (x.down.map i.succAbove))
  rw [mapSimplex_apply,mapSimplex_apply]
  rfl

variable (g : N → M) (hg : ContMDiffOn 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ g V) (hn : MapsTo g V W)
    (hl : ∀ x ∈ W,g (f x)=x) (hr : ∀ y ∈ V,f (g y)=y)

include hl in
theorem mapSimplex_inverse (n : ℕ) (s : (subsetSimplicial E M (W : Set M)) _⦋n⦌) :
    mapSimplex V W g hg hn n (mapSimplex W V f hf hm n s)=s := by
  apply subset_ext
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change (mapSimplex V W g hg hn n (mapSimplex W V f hf hm n s)).val.val.down.hom (ULift.up x.down)=_
  rw [mapSimplex_apply,mapSimplex_apply]
  exact hl _ ((SmoothSingular.mem_inSubset_iff W _ s.val).mp s.property x)

def faceEquiv : FaceEquiv (subsetSimplicial E M (W : Set M)) (subsetSimplicial E' N (V : Set N)) where
  toEquiv n := {
    toFun := mapSimplex W V f hf hm n
    invFun := mapSimplex V W g hg hn n
    left_inv := mapSimplex_inverse W V f hf hm g hg hn hl n
    right_inv := mapSimplex_inverse V W g hg hn f hf hm hr n }
  face := mapSimplex_face W V f hf hm

end ANNS.SmoothSingularDomains

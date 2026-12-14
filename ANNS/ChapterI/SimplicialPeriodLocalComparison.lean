module

public import ANNS.ChapterI.SimplicialSmallRestriction
public import ANNS.ChapterI.LinearOpenComplexComposition

/-! # Local-to-global comparison for actual period cochains

The target cochains are first restricted to the actual small simplices,
whose augmented Cech rows are exact. Local intersections lose no simplex.
The proved small-chain restriction then recovers the full target complex.
Positive local cohomology is allowed: only local comparison is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory TopologicalSpace Function
open scoped Simplicial

namespace ANNS.SimplicialOpen
open SimplicialCochains LinearOpenPresheaf NativeCechForms

universe u v w
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type w} (U : κ → Opens M)
    (K : ℕ → LinearOpenPresheaf.{u,v} M) (δ : ∀ q,Hom (K q) (K (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    (f : ∀ q,Hom (K q) (presheaf z q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (differential z q).component W ((f q).component W x))

def smallPeriodMap (q : ℕ) : Hom (K q) (presheaf ((small z U).ι ≫ z) q) :=
  Hom.comp (comparison ((small z U).ι ≫ z) z (small z U).ι rfl q) (f q)

include hf in
theorem smallPeriodMap_d (q : ℕ) (W : Opens M) (x : (K q).obj W) :
    (smallPeriodMap z U K f (q+1)).component W ((δ q).component W x)=
      (differential ((small z U).ι ≫ z) q).component W ((smallPeriodMap z U K f q).component W x) :=
  LinearOpenComplex.comp_d K (presheaf z) (presheaf ((small z U).ι ≫ z)) δ
    (differential z) (differential ((small z U).ι ≫ z)) f
    (comparison ((small z U).ι ≫ z) z (small z U).ι rfl) hf
    (comparison_d ((small z U).ι ≫ z) z (small z U).ι rfl) q W x

theorem smallPeriodLocalMap_eq (W : Opens M) (q : ℕ) :
    LinearOpenComplex.localMap K δ hδ (presheaf ((small z U).ι ≫ z))
      (differential ((small z U).ι ≫ z)) (differential_square ((small z U).ι ≫ z))
      (smallPeriodMap z U K f) (smallPeriodMap_d z U K δ f hf) W q=
        (cohomologyPullback ℂ (smallRestriction z U W) q).comp
          (LinearOpenComplex.localMap K δ hδ (presheaf z) (differential z) (differential_square z) f hf W q) := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (NonnegativeCohomology.boundaries (fun j ↦ (δ j).component W) (fun j ↦ hδ j W) q).mkQ_surjective x
  rfl

include hf in
theorem period_bijective_of_cover
    (hAK : ∀ q,(K q).AugmentationExact U) (hRK : ∀ q,(K q).RowsExact U)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (LinearOpenComplex.localMap K δ hδ (presheaf z) (differential z)
        (differential_square z) f hf (intersection U t) q)) (q : ℕ)
    (hsmall : Bijective (cohomologyPullback ℂ (smallRestriction z U (ambient U)) q)) :
    Bijective (LinearOpenComplex.localMap K δ hδ (presheaf z) (differential z)
      (differential_square z) f hf (ambient U) q) := by
  have hs := LinearOpenComplex.localMap_bijective_of_intersections K
    (presheaf ((small z U).ι ≫ z)) δ (differential ((small z U).ι ≫ z)) hδ
    (differential_square ((small z U).ι ≫ z)) (smallPeriodMap z U K f)
    (smallPeriodMap_d z U K δ f hf) U hAK
    (augmentationExact ((small z U).ι ≫ z) U
      (smallOn_of_covered ((small z U).ι ≫ z) U (small_covered z U)))
    hRK (rowsExact ((small z U).ι ≫ z) U) (by
      intro p t k
      rw [smallPeriodLocalMap_eq z U K δ hδ f hf]
      apply (smallRestriction_bijective z U (intersection U t) (t 0) _ k).comp (hloc p t k)
      intro x hx
      exact hx 0) q
  rw [smallPeriodLocalMap_eq z U K δ hδ f hf] at hs
  constructor
  · intro x y hxy
    apply hs.1
    exact congrArg (cohomologyPullback ℂ (smallRestriction z U (ambient U)) q) hxy
  · intro y
    obtain ⟨x,hx⟩ := hs.2 (cohomologyPullback ℂ (smallRestriction z U (ambient U)) q y)
    exact ⟨x,hsmall.1 hx⟩

end ANNS.SimplicialOpen

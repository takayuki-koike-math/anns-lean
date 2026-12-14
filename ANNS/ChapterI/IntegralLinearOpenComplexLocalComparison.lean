module

public import ANNS.ChapterI.IntegralLinearOpenComplexMappingFiber

/-! # Actual global comparison from all-degree local comparison

No contractibility or local positive-degree vanishing is required. A
local quasi-isomorphism on every intersection is enough, provided the two
actual augmented Cech rows are exact. The proof applies the acyclic
mapping-fiber criterion to the actual sections and their restrictions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.LinearOpenComplex
open NativeCechForms ANNS.Integral.LinearOpenPresheaf
universe u v v' w

variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (L : ℕ → LinearOpenPresheaf.{u,v'} M)
    (δ : ∀ q,Hom (K q) (K (q+1))) (ε : ∀ q,Hom (L q) (L (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    (hε : ∀ q W x,(ε (q+1)).component W ((ε q).component W x)=0)
    (f : ∀ q,Hom (K q) (L q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (ε q).component W ((f q).component W x))
    {ι : Type w} (U : ι → Opens M)

theorem localMap_bijective_of_intersections
    (hAK : ∀ q,(K q).AugmentationExact U) (hAL : ∀ q,(L q).AugmentationExact U)
    (hRK : ∀ q,(K q).RowsExact U) (hRL : ∀ q,(L q).RowsExact U)
    (h : ∀ p (t : Fin (p+1) → ι) q,
      Bijective (localMap K δ hδ L ε hε f hf (intersection U t) q)) (q : ℕ) :
    Bijective (localMap K δ hδ L ε hε f hf (ambient U) q) := by
  apply NonnegativeMappingFiber.bijective_of_acyclic
  intro k
  apply globally_acyclic_of_locally_acyclic (mappingFiber K L) (mappingFiberD K L δ ε f)
    (mappingFiberD_square K L δ ε hδ hε f hf) U
    (mappingFiber_augmentationExact K L U hAK hAL) (mappingFiber_rowsExact K L U hRK hRL)
  intro p t j
  exact NonnegativeMappingFiber.acyclic_of_bijective
    (fun a ↦ (δ a).component (intersection U t)) (fun a ↦ hδ a (intersection U t))
    (fun a ↦ (ε a).component (intersection U t)) (fun a ↦ hε a (intersection U t))
    (fun a ↦ (f a).component (intersection U t)) (fun a ↦ hf a (intersection U t))
    (h p t) j

end ANNS.Integral.LinearOpenComplex

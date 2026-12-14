module

public import ANNS.ChapterI.IntegralLinearOpenPresheafProducts
public import ANNS.ChapterI.IntegralNonnegativeMappingFiberComparison
public import ANNS.ChapterI.IntegralLinearOpenComplexAcyclic

/-! # The mapping fiber of an actual complex of linear open presheaves

The fiber inherits the proved exact augmented rows from the two input
complexes. Its sections are the literal nonnegative mapping fiber.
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

def previousPresheaf (q : ℕ) : LinearOpenPresheaf.{u,v'} M where
  obj W := AddCommGrpCat.of (NonnegativeMappingFiber.Previous (fun j ↦ (L j).obj W) q)
  restriction V W h := by
    cases q with
    | zero => exact 0
    | succ q => exact (L q).restriction V W h
  restriction_refl W x := by
    cases q with
    | zero => exact Subsingleton.elim _ _
    | succ q => exact (L q).restriction_refl W x
  restriction_comp V W Z h h' x := by
    cases q with
    | zero => exact Subsingleton.elim _ _
    | succ q => exact (L q).restriction_comp V W Z h h' x

def previousDifferential (q : ℕ) : Hom (previousPresheaf L q) (L q) where
  component W := NonnegativeMappingFiber.previousD (fun j ↦ (ε j).component W) q
  natural V W h x := by
    cases q with
    | zero => exact (map_zero _).symm
    | succ q => exact (ε q).natural V W h x

def mappingFiber (q : ℕ) : LinearOpenPresheaf.{u,max v v'} M :=
  LinearOpenPresheaf.prod (K q) (previousPresheaf L q)

def mappingFiberD (q : ℕ) : Hom (mappingFiber K L q) (mappingFiber K L (q+1)) where
  component W := NonnegativeMappingFiber.d (fun j ↦ (δ j).component W)
    (fun j ↦ (ε j).component W) (fun j ↦ (f j).component W) q
  natural V W h x := by
    apply Prod.ext
    · exact (δ q).natural V W h x.1
    · change (f q).component V ((K q).restriction V W h x.1)-
        (previousDifferential L ε q).component V ((previousPresheaf L q).restriction V W h x.2)=
          (L q).restriction V W h ((f q).component W x.1-(previousDifferential L ε q).component W x.2)
      rw [(f q).natural,(previousDifferential L ε q).natural,map_sub]

theorem mappingFiberD_eq (q : ℕ) (W : Opens M) (x : (mappingFiber K L q).obj W) :
    (mappingFiberD K L δ ε f q).component W x=
      NonnegativeMappingFiber.d (fun j ↦ (δ j).component W) (fun j ↦ (ε j).component W)
        (fun j ↦ (f j).component W) q x := rfl

include hδ hε hf in
theorem mappingFiberD_square (q : ℕ) (W : Opens M) (x : (mappingFiber K L q).obj W) :
    (mappingFiberD K L δ ε f (q+1)).component W ((mappingFiberD K L δ ε f q).component W x)=0 := by
  rw [mappingFiberD_eq,mappingFiberD_eq]
  exact NonnegativeMappingFiber.d_square (fun j ↦ (δ j).component W) (fun j ↦ hδ j W)
    (fun j ↦ (ε j).component W) (fun j ↦ hε j W)
    (fun j ↦ (f j).component W) (fun j ↦ hf j W) q x

variable {ι : Type w} (U : ι → Opens M)

theorem mappingFiber_rowsExact (hK : ∀ q,(K q).RowsExact U) (hL : ∀ q,(L q).RowsExact U)
    (q : ℕ) : (mappingFiber K L q).RowsExact U := by
  apply LinearOpenPresheaf.prod_rowsExact _ _ U (hK q)
  cases q with
  | zero =>
    let : ∀ W,Subsingleton ((previousPresheaf L 0).obj W) := fun _ ↦ inferInstanceAs (Subsingleton PUnit)
    exact LinearOpenPresheaf.rowsExact_of_subsingleton _ U
  | succ q => exact hL q

theorem mappingFiber_augmentationExact
    (hK : ∀ q,(K q).AugmentationExact U) (hL : ∀ q,(L q).AugmentationExact U)
    (q : ℕ) : (mappingFiber K L q).AugmentationExact U := by
  apply LinearOpenPresheaf.prod_augmentationExact _ _ U (hK q)
  cases q with
  | zero =>
    let : ∀ W,Subsingleton ((previousPresheaf L 0).obj W) := fun _ ↦ inferInstanceAs (Subsingleton PUnit)
    exact LinearOpenPresheaf.augmentationExact_of_subsingleton _ U
  | succ q => exact hL q

end ANNS.Integral.LinearOpenComplex

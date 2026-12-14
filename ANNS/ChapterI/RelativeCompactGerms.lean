module

public import ANNS.ChapterI.CompactGermExactness

/-! # Passage from relative local isomorphisms to vanishing near a compact set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.LinearOpenComplex

open LinearOpenPresheaf NonnegativeCohomology


universe u v v'
variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (L : ℕ → LinearOpenPresheaf.{u,v'} M)
    (δ : ∀ q,Hom (K q) (K (q+1))) (ε : ∀ q,Hom (L q) (L (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    (hε : ∀ q W x,(ε (q+1)).component W ((ε q).component W x)=0)
    (f : ∀ q,Hom (K q) (L q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (ε q).component W ((f q).component W x))


variable (hK : ∀ q,(K q).Binary) (hL : ∀ q,(L q).Binary)

def LocalComparison (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ W : Opens M, x ∈ W → ∃ U : Opens M, x ∈ U ∧ U ≤ W ∧ ∀ p,
    Bijective (cohomologyMap (fun j ↦ (δ j).component U) (fun j ↦ hδ j U)
      (fun j ↦ (ε j).component U) (fun j ↦ hε j U)
      (fun j ↦ (f j).component U) (fun j ↦ hf j U) p)

theorem relative_basis (S : Set M) (hl : LocalComparison K L δ ε hδ hε f hf S) :
    ExactBasis (mappingFiber K L) (mappingFiberD K L δ ε f) S := by
  intro x hx W hw
  obtain ⟨U,hxU,hU,H⟩ := hl x hx W hw
  refine ⟨U,hxU,hU,?_⟩
  intro p z hz
  let d := NonnegativeMappingFiber.d (fun j ↦ (δ j).component U)
    (fun j ↦ (ε j).component U) (fun j ↦ (f j).component U)
  have hd := NonnegativeMappingFiber.d_square (fun j ↦ (δ j).component U) (fun j ↦ hδ j U)
    (fun j ↦ (ε j).component U) (fun j ↦ hε j U) (fun j ↦ (f j).component U) (fun j ↦ hf j U)
  let := NonnegativeMappingFiber.acyclic_of_bijective (fun j ↦ (δ j).component U) (fun j ↦ hδ j U)
    (fun j ↦ (ε j).component U) (fun j ↦ hε j U) (fun j ↦ (f j).component U) (fun j ↦ hf j U) H p
  exact (NonnegativeMappingFiber.classOf_zero_iff_previous d hd p ⟨z,hz⟩).mp (Subsingleton.elim _ _)

theorem primitive_fst (p : ℕ) (U : Opens M) (z : (mappingFiber K L p).obj U)
    (hz : HasPrimitive (mappingFiber K L) (mappingFiberD K L δ ε f) p U z) :
    HasPrimitive K δ p U z.1 := by
  cases p with
  | zero =>
    rw [primitive_zero_iff] at hz ⊢
    exact congrArg Prod.fst hz
  | succ p =>
    obtain ⟨y,hy⟩ := hz
    exact ⟨y.1,congrArg Prod.fst hy⟩

variable [T2Space M] [LocallyCompactSpace M]
include hK hL in
theorem relative_exact_near (S : Set M) (hs : IsCompact S)
    (hl : LocalComparison K L δ ε hδ hε f hf S) (W : Opens M) (hw : S ⊆ W)
    (p : ℕ) (z : (K p).obj W) (hz : (δ p).component W z=0)
    (ht : HasPrimitive L ε p W ((f p).component W z)) : ExactNear K δ p S W z := by
  obtain ⟨b,hb⟩ := ht
  let y : (mappingFiber K L p).obj W := (z,b)
  have hy : (mappingFiberD K L δ ε f p).component W y=0 := by
    apply Prod.ext
    · exact hz
    · exact sub_eq_zero.mpr hb.symm
  obtain ⟨U,hU,hsU,H⟩ := exactNear_compact (mappingFiber K L) (mappingFiberD K L δ ε f)
    (mappingFiberD_square K L δ ε hδ hε f hf)
    (fun q ↦ (hK q).prod (binary_previous hL q)) p S hs
    (relative_basis K L δ ε hδ hε f hf S hl) W hw y hy
  exact ⟨U,hU,hsU,primitive_fst K L δ ε f p U _ H⟩

end ANNS.LinearOpenComplex

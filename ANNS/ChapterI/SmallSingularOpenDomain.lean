module

public import ANNS.ChapterI.SmallSingularOpenCover
public import ANNS.ChapterI.CechNerveEquivalence

/-! # Ordinary cohomology of a subspace covered by ambient opens

The target is the ordinary singular cohomology of the actual subtype,
not the ambient space. The Cech nerve is transported without changing
its index tuples or differential.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set

namespace ANNS.SmallSingular

variable {X κ : Type*} [TopologicalSpace X] (W : Set X) (U : κ → Set X)
    (hUW : ∀ i,U i ⊆ W)

def subspaceCover : κ → Set W := fun i ↦ Subtype.val ⁻¹' U i

omit [TopologicalSpace X] in
include hUW in
theorem subspaceCover_nerve (q : ℕ) (t : Fin (q+1) → κ) :
    (∃ x,∀ i,x ∈ U (t i)) ↔ ∃ y,∀ i,y ∈ subspaceCover W U (t i) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨x,hUW (t 0) (hx 0)⟩,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.val,hx⟩

def subspaceIntersectionHomeomorph (q : ℕ) (t : Fin (q+1) → κ) :
    (⋂ i,U (t i)) ≃ₜ (⋂ i,subspaceCover W U (t i)) where
  toFun x := ⟨⟨x.val,hUW (t 0) ((mem_iInter.mp x.property) 0)⟩,
    mem_iInter.mpr (fun i ↦ (mem_iInter.mp x.property) i)⟩
  invFun y := ⟨y.val.val,mem_iInter.mpr (fun i ↦ (mem_iInter.mp y.property) i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x ∈ W,∃ i,x ∈ U i)
    (hgood : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))

include hU in
theorem subspaceCover_open (i : κ) : IsOpen (subspaceCover W U i) :=
  (hU i).preimage continuous_subtypeVal

omit [TopologicalSpace X] in
include hcover in
theorem subspaceCover_covers (x : W) : ∃ i,x ∈ subspaceCover W U i := hcover x.val x.property

include hUW hgood in
theorem subspaceCover_good (q : ℕ) (t : Fin (q+1) → κ)
    (h : (⋂ i,subspaceCover W U (t i)).Nonempty) :
    ContractibleSpace (⋂ i,subspaceCover W U (t i)) := by
  have hne : (⋂ i,U (t i)).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x.val,mem_iInter.mpr (fun i ↦ (mem_iInter.mp hx) i)⟩
  let := hgood q t hne
  exact (subspaceIntersectionHomeomorph W U hUW q t).symm.contractibleSpace

variable (F : Type*) [AddCommGroup F] [Module ℂ F]

def ordinaryDomainCechEquiv (n : ℕ) : AlgebraicTopology.SingularCohomology W F n ≃ₗ[ℂ]
    CechComplexCoefficients.Cohomology U F n :=
  (goodOpenCoverOrdinaryCechEquiv W (subspaceCover W U) (subspaceCover_open W U hU)
    (subspaceCover_covers W U hcover) F (subspaceCover_good W U hUW hgood) n).trans
      (CechComplexCoefficients.nerveCohomologyEquiv U (subspaceCover W U)
        (subspaceCover_nerve W U hUW) F n).symm

end ANNS.SmallSingular

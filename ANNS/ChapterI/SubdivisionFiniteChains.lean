module

public import ANNS.ChapterI.SubdivisionCycleHomotopy
public import ANNS.ChapterI.SimplicialCochainEvaluation

/-! # Eventual smallness of simplices implies eventual smallness of chains

A single iterate works for every summand of an actual finite integer
chain. No uniform subdivision depth over all singular simplices is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial DirectSum Classical

namespace ANNS.Subdivision

variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (P : Submodule R B) (s : B →ₗ[R] B) (hs : ∀ x ∈ P,s x ∈ P)

include hs in
theorem pow_mem_add (N M : ℕ) {x : B} (hx : (s^N) x ∈ P) : (s^(N+M)) x ∈ P := by
  rw [Nat.add_comm N M,pow_add,mul_apply_eq_comp]
  exact pow_mem P s hs M hx

def eventuallySmall : Submodule R B where
  carrier := {x | ∃ N,(s^N) x ∈ P}
  zero_mem' := ⟨0,by simpa only [pow_zero,one_apply_eq_self] using P.zero_mem⟩
  add_mem' := by
    rintro x y ⟨N,hN⟩ ⟨M,hM⟩
    refine ⟨N+M,?_⟩
    rw [map_add]
    apply P.add_mem (pow_mem_add P s hs N M hN)
    simpa only [Nat.add_comm] using pow_mem_add P s hs M N hM
  smul_mem' := by
    rintro z x ⟨N,hN⟩
    exact ⟨N,by rw [map_smul]; exact P.smul_mem z hN⟩

end ANNS.Subdivision

namespace ANNS.SimplicialCochains

universe u
variable (X : SSet.{u}) (n : ℕ)

theorem chains_mem_of_generators (P : Submodule ℤ ((integerComplex X).X n))
    (hP : ∀ s : X _⦋n⦌,
      (X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1) ∈ P)
    (x : (integerComplex X).X n) : x ∈ P := by
  have H : ∀ a : ⨁ _ : X _⦋n⦌,ULift.{u} ℤ,(chainDirectSumEquiv X n).symm a ∈ P := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simpa only [map_zero] using P.zero_mem
    | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
    | of i a =>
      change (chainDirectSumEquiv X n).symm (DirectSum.lof ℤ _ (fun _ ↦ ULift.{u} ℤ) i a) ∈ P
      rw [chainDirectSumEquiv_symm_lof]
      have ha : a=a.down • (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
        apply ULift.ext
        simp
      rw [ha,map_zsmul]
      exact P.toAddSubgroup.zsmul_mem (hP i) a.down
  simpa only [LinearEquiv.symm_apply_apply] using H (chainDirectSumEquiv X n x)

theorem eventually_small_of_generators (P : Submodule ℤ ((integerComplex X).X n))
    (s : (integerComplex X).X n →ₗ[ℤ] (integerComplex X).X n)
    (hs : ∀ x ∈ P,s x ∈ P)
    (hgen : ∀ σ : X _⦋n⦌,∃ N,(s^N)
      ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ).hom (ULift.up 1)) ∈ P)
    (x : (integerComplex X).X n) : ∃ N,(s^N) x ∈ P :=
  chains_mem_of_generators X n (Subdivision.eventuallySmall P s hs) hgen x

end ANNS.SimplicialCochains

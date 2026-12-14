module

public import ANNS.ChapterI.NonnegativeCohomologyAdapter
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Kernel/image quotients agree with mathlib cochain homology

The comparison includes degree zero, where the incoming differential and
the boundary submodule both vanish. No exactness assumption is introduced.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory

namespace ANNS.NonnegativeCohomology

universe u
variable {C : ℕ → Type u} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)

def complex : CochainComplex (ModuleCat.{u} ℂ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℂ (C n))
    (fun n ↦ ModuleCat.ofHom (δ n)) (fun n ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact hδ n)

def homologyEquiv (n : ℕ) : (complex δ hδ).homology n ≃ₗ[ℂ] Cohomology δ hδ n := by
  cases n with
  | zero =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (0 : C 0 →ₗ[ℂ] C 0) (δ 0) (by simp)
    have eS : (complex δ hδ).sc' 0 0 1 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of.d])
    have e := (((complex δ hδ).homologyIsoSc' 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    have hr : S.moduleCatToCycles.range=boundaries δ hδ 0 := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x,rfl⟩
      exact Subtype.ext rfl
    exact e.trans (Submodule.quotEquivOfEq _ _ hr)
  | succ n =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (δ n) (δ (n+1)) (by
        apply LinearMap.ext
        exact hδ n)
    have eS : (complex δ hδ).sc' n (n+1) (n+1+1) ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',CochainComplex.of_d])
    exact (((complex δ hδ).homologyIsoSc' n (n+1) (n+1+1)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1))) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv

end ANNS.NonnegativeCohomology

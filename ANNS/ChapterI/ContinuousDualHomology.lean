module

public import ANNS.ChapterI.ContinuousDualComplexMaps
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # The transpose complex and its categorical homology

The kernel/range definition of continuous-dual cohomology agrees with
mathlib homology. The endpoint at zero test degree is included explicitly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory

namespace ANNS.ContinuousDualComplex

universe u
variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] (d : ∀ p,C p →L[ℂ] C (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0)

local instance instContinuousDualHomologyAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance instContinuousDualHomologyModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module

def complex : ChainComplex (ModuleCat.{u} ℂ) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of ℂ (Current (C := C) p))
    (fun p ↦ ModuleCat.ofHom (differential d p).toLinearMap) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact differential_square d hd p)

def homologyEquiv (p : ℕ) : (complex d hd).homology p ≃ₗ[ℂ] Cohomology d hd p := by
  cases p with
  | zero =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (differential d 0).toLinearMap
        (0 : Current (C := C) 0 →ₗ[ℂ] Current (C := C) 0) (by simp)
    have eS : (complex d hd).sc' 1 0 0 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
    have e := (((complex d hd).homologyIsoSc' 1 0 0
      (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    let ec : S.g.hom.ker ≃ₗ[ℂ] cycles d 0 := LinearEquiv.ofEq _ _ (LinearMap.ker_zero)
    have hr : S.moduleCatToCycles.range.map ec.toLinearMap=(boundary d hd 0).range := by
      apply le_antisymm
      · rintro _ ⟨T,⟨R,rfl⟩,rfl⟩
        exact ⟨R,Subtype.ext rfl⟩
      · rintro _ ⟨R,rfl⟩
        exact ⟨S.moduleCatToCycles R,⟨R,rfl⟩,Subtype.ext rfl⟩
    exact e.trans (Submodule.Quotient.equiv _ _ ec hr)
  | succ p =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (differential d (p+1)).toLinearMap
        (differential d p).toLinearMap (by
          apply LinearMap.ext
          exact differential_square d hd p)
    have eS : (complex d hd).sc' (p+1+1) (p+1) p ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
    exact (((complex d hd).homologyIsoSc' (p+1+1) (p+1) p
      (ChainComplex.prev ℕ (p+1)) (ChainComplex.next_nat_succ p)) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv

theorem current_subsingleton (p : ℕ) [Subsingleton (C p)] :
    Subsingleton (Current (C := C) p) := by
  refine ⟨fun S T ↦ ContinuousLinearMap.ext (fun η ↦ ?_)⟩
  rw [Subsingleton.elim η 0,map_zero,map_zero]

theorem quotient_subsingleton (p : ℕ) [Subsingleton (C p)] :
    Subsingleton (Cohomology d hd p) := by
  let := current_subsingleton (C := C) p
  exact cohomology_subsingleton d hd p (fun T ↦ ⟨0,Subsingleton.elim _ _⟩)

end ANNS.ContinuousDualComplex

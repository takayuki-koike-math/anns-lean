module

public import ANNS.ChapterI.ModuleHomologyRepresentatives
public import ANNS.ChapterI.ContinuousDualHomology

/-! # Actual representatives of continuous-dual homology

The standard categorical homology equivalence preserves the class of the
actual current. The zero test-degree endpoint is included with its real
incoming transpose image and zero outgoing differential.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory

namespace ANNS.ContinuousDualComplex

universe u
variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] (d : ∀ p,C p →L[ℂ] C (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0)

local instance dualRepresentativeAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance dualRepresentativeModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module

theorem cycle_next_zero (p : ℕ) (a : cycles d p) :
    (forget₂ (ModuleCat ℂ) Ab).map
      ((complex d hd).d p ((ComplexShape.down ℕ).next p)) a.val=0 := by
  cases p with
  | zero => simp [complex]
  | succ p =>
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)]
    simp only [complex,ChainComplex.of_d]
    exact a.property

def homologyClass (p : ℕ) (a : cycles d p) : (complex d hd).homology p :=
  ((complex d hd).homologyπ p).hom ((complex d hd).cyclesMk a.val
    ((ComplexShape.down ℕ).next p) rfl (cycle_next_zero d hd p a))

theorem homologyEquiv_homologyClass (p : ℕ) (a : cycles d p) :
    homologyEquiv d hd p (homologyClass d hd p a)=classOf d hd p a := by
  cases p with
  | zero =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (differential d 0).toLinearMap
        (0 : Current (C := C) 0 →ₗ[ℂ] Current (C := C) 0) (by simp)
    let eS : (complex d hd).sc' 1 0 0 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
    let ec : S.g.hom.ker ≃ₗ[ℂ] cycles d 0 := LinearEquiv.ofEq _ _ (LinearMap.ker_zero)
    have hr : S.moduleCatToCycles.range.map ec.toLinearMap=(boundary d hd 0).range := by
      apply le_antisymm
      · rintro _ ⟨T,⟨R,rfl⟩,rfl⟩
        exact ⟨R,Subtype.ext rfl⟩
      · rintro _ ⟨R,rfl⟩
        exact ⟨S.moduleCatToCycles R,⟨R,rfl⟩,Subtype.ext rfl⟩
    let a' : S.g.hom.ker := ⟨a.val,by change (0 : Current (C := C) 0 →ₗ[ℂ] _) a.val=0; rfl⟩
    have hq : (ModuleHomologyRepresentatives.quotientIso (complex d hd) 1 0 0
        (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero S eS).hom.hom
          (homologyClass d hd 0 a)=Submodule.Quotient.mk a' := by
      apply ModuleHomologyRepresentatives.quotientIso_apply
      exact (complex d hd).i_cyclesMk a.val ((ComplexShape.down ℕ).next 0) rfl
        (cycle_next_zero d hd 0 a)
    change (Submodule.Quotient.equiv _ _ ec hr)
      ((ModuleHomologyRepresentatives.quotientIso (complex d hd) 1 0 0
        (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero S eS).hom.hom
          (homologyClass d hd 0 a))=classOf d hd 0 a
    rw [show (ModuleHomologyRepresentatives.quotientIso (complex d hd) 1 0 0
      (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero S eS).hom.hom
        (homologyClass d hd 0 a)=Submodule.Quotient.mk a' from hq]
    rfl
  | succ p =>
    let S : ShortComplex (ModuleCat.{u} ℂ) :=
      ShortComplex.moduleCatMk (differential d (p+1)).toLinearMap
        (differential d p).toLinearMap (by
          apply LinearMap.ext
          exact differential_square d hd p)
    let eS : (complex d hd).sc' (p+1+1) (p+1) p ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
    change (ModuleHomologyRepresentatives.quotientIso (complex d hd) (p+1+1) (p+1) p
      (ChainComplex.prev ℕ (p+1)) (ChainComplex.next_nat_succ p) S eS).hom.hom
        (homologyClass d hd (p+1) a)=Submodule.Quotient.mk a
    apply ModuleHomologyRepresentatives.quotientIso_apply
    exact (complex d hd).i_cyclesMk a.val ((ComplexShape.down ℕ).next (p+1)) rfl
      (cycle_next_zero d hd (p+1) a)

theorem homologyClass_surjective (p : ℕ) : Function.Surjective (homologyClass d hd p) := by
  intro x
  obtain ⟨a,ha⟩ := classOf_surjective d hd p (homologyEquiv d hd p x)
  refine ⟨a,(homologyEquiv d hd p).injective ?_⟩
  rw [homologyEquiv_homologyClass]
  exact ha

end ANNS.ContinuousDualComplex

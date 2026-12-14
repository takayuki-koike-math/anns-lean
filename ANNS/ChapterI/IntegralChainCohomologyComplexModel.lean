module

public import ANNS.ChapterI.ChainCohomology
public import ANNS.ChapterI.DualHomologyScalars
public import ANNS.ChapterI.IntegralNonnegativeCohomologyEquiv

/-! # The nonnegative complex of actual integer-chain duals

The quotient here agrees with `ChainCohomology.cohomology`, including
degree zero. Integer scalars are the actual coefficient action.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.ChainCohomology
open _root_.ANNS.ChainCohomology

universe u v
variable (K : ChainComplex (ModuleCat.{u} ℤ) ℕ)
    (F : Type v) [AddCommGroup F]

def complexDifferential (n : ℕ) : (K.X n →ₗ[ℤ] F) →ₗ[ℤ] (K.X (n+1) →ₗ[ℤ] F) where
  toFun f := f.comp (K.d (n+1) n).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complexDifferential_square (n : ℕ) (f : K.X n →ₗ[ℤ] F) :
    complexDifferential K F (n+1) (complexDifferential K F n f)=0 := by
  ext x
  change f ((K.d (n+1) n).hom ((K.d (n+1+1) (n+1)).hom x))=0
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (K.d_comp_d (n+1+1) (n+1) n)) x
  change (K.d (n+1) n).hom ((K.d (n+1+1) (n+1)).hom x)=0 at h
  rw [h,map_zero]

abbrev ComplexCohomology (n : ℕ) :=
  NonnegativeCohomology.Cohomology (complexDifferential K F) (complexDifferential_square K F) n

theorem mem_dualCycles_iff (n : ℕ) (f : K.X n →ₗ[ℤ] F) :
    f ∈ (DualHomology.precomp (M := F) (K.sc n).f.hom).ker ↔
      complexDifferential K F n f=0 := by
  change f.comp (K.d ((ComplexShape.down ℕ).prev n) n).hom=0 ↔ _
  simp only [LinearMap.ext_iff,LinearMap.comp_apply,LinearMap.zero_apply,
    complexDifferential]
  rw [ChainComplex.prev ℕ n]
  rfl

def complexCyclesEquiv (n : ℕ) :
    NonnegativeCohomology.cycles (complexDifferential K F) n ≃ₗ[ℤ]
      (DualHomology.precomp (M := F) (K.sc n).f.hom).ker where
  toFun x := ⟨x.val,(mem_dualCycles_iff K F n x.val).mpr x.property⟩
  invFun x := ⟨x.val,(mem_dualCycles_iff K F n x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_boundary_zero :
    (DualHomology.dualToCycles (M := F) (K.sc 0).f.hom (K.sc 0).g.hom
      (boundary_comp K 0)).range=⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨f,rfl⟩
  apply Subtype.ext
  change f.comp (K.sc 0).g.hom=0
  simp [HomologicalComplex.sc,HomologicalComplex.shortComplexFunctor,
    HomologicalComplex.shortComplexFunctor',ChainComplex.next_nat_zero]

theorem complexCyclesEquiv_boundaries (n : ℕ) :
    ((NonnegativeCohomology.boundaries (complexDifferential K F)
      (complexDifferential_square K F) n).restrictScalars ℤ).map
        (complexCyclesEquiv K F n).toLinearMap=
      (DualHomology.dualToCycles (M := F) (K.sc n).f.hom (K.sc n).g.hom
        (boundary_comp K n)).range := by
  cases n with
  | zero =>
    rw [dual_boundary_zero]
    exact Submodule.map_bot _
  | succ n =>
    ext x
    change (∃ y, (∃ f, NonnegativeCohomology.boundary (complexDifferential K F)
        (complexDifferential_square K F) n f=y) ∧ complexCyclesEquiv K F (n+1) y=x) ↔ _
    constructor
    · rintro ⟨y,⟨f,rfl⟩,rfl⟩
      change ∃ g, _ = _
      simp only [Subtype.ext_iff]
      change ∃ g : K.X ((ComplexShape.down ℕ).next (n+1)) →ₗ[ℤ] F,
        g.comp (K.d (n+1) ((ComplexShape.down ℕ).next (n+1))).hom = _
      rw [ChainComplex.next_nat_succ n]
      exact ⟨f,rfl⟩
    · intro hx
      change ∃ g, _ = _ at hx
      simp only [Subtype.ext_iff] at hx
      change ∃ g : K.X ((ComplexShape.down ℕ).next (n+1)) →ₗ[ℤ] F,
        g.comp (K.d (n+1) ((ComplexShape.down ℕ).next (n+1))).hom = x.val at hx
      rw [ChainComplex.next_nat_succ n] at hx
      obtain ⟨f,hf⟩ := hx
      exact ⟨NonnegativeCohomology.boundary (complexDifferential K F)
        (complexDifferential_square K F) n f,⟨f,rfl⟩,Subtype.ext hf⟩

def complexCohomologyIntEquiv (n : ℕ) : ComplexCohomology K F n ≃ₗ[ℤ] cohomology K F n :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.trans
    (Submodule.Quotient.equiv _ _ (complexCyclesEquiv K F n)
      (complexCyclesEquiv_boundaries K F n))

open scoped ANNS.DualHomology

def complexCohomologyEquiv (n : ℕ) : ComplexCohomology K F n ≃ₗ[ℤ] cohomology K F n :=
  { complexCohomologyIntEquiv K F n with
    map_smul' := by
      intro z x
      obtain ⟨a,rfl⟩ := (NonnegativeCohomology.boundaries (complexDifferential K F)
        (complexDifferential_square K F) n).mkQ_surjective x
      rfl }

theorem complexCohomologyEquiv_classOf (n : ℕ)
    (x : NonnegativeCohomology.cycles (complexDifferential K F) n) :
    complexCohomologyEquiv K F n
        (NonnegativeCohomology.classOf (complexDifferential K F) (complexDifferential_square K F) n x)=
      Submodule.Quotient.mk (complexCyclesEquiv K F n x) := rfl

end ANNS.Integral.ChainCohomology

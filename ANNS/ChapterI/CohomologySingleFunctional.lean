module

public import ANNS.ChapterI.TopologicalDualCohomology

/-! # Computing a cohomology space by one linear functional

An explicit functional on cycles, with kernel equal to the actual boundaries
and with full scalar image, computes the original cohomology quotient.
-/

@[expose] public section
noncomputable section
open Function

namespace ANNS.TopologicalCohomology

variable {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f=0)
    (L : g.ker →ₗ[ℂ] ℂ) (hL : (boundary f g hfg).range=L.ker)
    (hLs : Surjective L)

def singleFunctional : Cohomology f g hfg →ₗ[ℂ] ℂ :=
  (boundary f g hfg).range.liftQ L hL.le

omit [IsTopologicalAddGroup B] in
theorem singleFunctional_mk (x : g.ker) :
    singleFunctional f g hfg L hL (Submodule.Quotient.mk x)=L x := rfl

omit [IsTopologicalAddGroup B] in
include hLs in
theorem singleFunctional_bijective : Bijective (singleFunctional f g hfg L hL) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (boundary f g hfg).range.mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [hL]
    exact hz
  · intro c
    obtain ⟨x,hx⟩ := hLs c
    exact ⟨Submodule.Quotient.mk x,hx⟩

def singleFunctionalEquiv : Cohomology f g hfg ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (singleFunctional f g hfg L hL)
    (singleFunctional_bijective f g hfg L hL hLs)

omit [IsTopologicalAddGroup B] in
theorem singleFunctionalEquiv_mk (x : g.ker) :
    singleFunctionalEquiv f g hfg L hL hLs (Submodule.Quotient.mk x)=L x := rfl

variable [ContinuousSMul ℂ B]

def singleFunctionalContinuousEquiv (hLc : Continuous L) : Cohomology f g hfg ≃L[ℂ] ℂ where
  toLinearEquiv := singleFunctionalEquiv f g hfg L hL hLs
  continuous_toFun := (boundary f g hfg).range.isQuotientMap_mkQ.continuous_iff.mpr hLc
  continuous_invFun := by
    let e := singleFunctionalEquiv f g hfg L hL hLs
    have he (z : ℂ) : e.symm z=z • e.symm 1 := by
      rw [← e.symm.map_smul]
      simp
    exact (continuous_id.smul continuous_const).congr (fun z ↦ (he z).symm)

end ANNS.TopologicalCohomology

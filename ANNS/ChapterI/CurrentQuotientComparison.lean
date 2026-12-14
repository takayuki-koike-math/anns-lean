module

public import ANNS.ChapterI.IntegerCurrentComplex
public import ANNS.ChapterI.SignedDualCohomology
public import ANNS.ChapterI.FrechetZeroDuality

/-! # Uniform current quotients agree with the Frechet duality quotients

The comparison is induced by the identical current. In positive test
degree it gives the earlier signed two-map quotient; at test degree zero
it gives the actual transpose cokernel. No closed-range assumption is
needed for these identifications of definitions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

namespace ANNS.ContinuousDualComplex

variable {C : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,IsTopologicalAddGroup (C p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (hd : ∀ p,(d (p+1)).comp (d p)=0)

local instance instCurrentQuotientComparisonAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance instCurrentQuotientComparisonModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module

def successorEquiv (p : ℕ) : Cohomology d hd (p+1) ≃ₗ[ℂ]
    TopologicalCohomology.DualCohomology (d p) (d (p+1)) (hd p) := LinearEquiv.refl ℂ _

def successorSignedEquiv (p : ℕ) (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    Cohomology d hd (p+1) ≃ₗ[ℂ]
      TopologicalCohomology.SignedDualCohomology (d p) (d (p+1)) (hd p) s t :=
  (successorEquiv d hd p).trans (TopologicalCohomology.signedDualEquiv _ _ _ s t hs ht).symm

def zeroEquiv : Cohomology d hd 0 ≃ₗ[ℂ] TopologicalCohomology.ZeroDualCohomology (d 0) 1 := by
  let e : cycles d 0 ≃ₗ[ℂ] Current (C := C) 0 := Submodule.topEquiv
  apply Submodule.Quotient.equiv _ _ e
  apply le_antisymm
  · rintro _ ⟨T,⟨R,rfl⟩,rfl⟩
    refine ⟨R,?_⟩
    apply ContinuousLinearMap.ext
    intro η
    change (1 : ℂ)*R (d 0 η)=R (d 0 η)
    exact one_mul _
  · rintro _ ⟨R,rfl⟩
    refine ⟨boundary d hd 0 R,⟨R,rfl⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro η
    change R (d 0 η)=(1 : ℂ)*R (d 0 η)
    exact (one_mul _).symm

def zeroSignedEquiv (s : ℂ) (hs : s ≠ 0) :
    Cohomology d hd 0 ≃ₗ[ℂ] TopologicalCohomology.ZeroDualCohomology (d 0) s := by
  let e : cycles d 0 ≃ₗ[ℂ] Current (C := C) 0 := Submodule.topEquiv
  apply Submodule.Quotient.equiv _ _ e
  apply le_antisymm
  · rintro _ ⟨T,⟨R,rfl⟩,rfl⟩
    refine ⟨s⁻¹ • R,?_⟩
    apply ContinuousLinearMap.ext
    intro η
    change s*(s⁻¹*R (d 0 η))=R (d 0 η)
    rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  · rintro _ ⟨R,rfl⟩
    refine ⟨boundary d hd 0 (s • R),⟨s • R,rfl⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro η
    rfl

end ANNS.ContinuousDualComplex

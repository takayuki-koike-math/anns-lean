module

public import ANNS.ChapterI.ContinuousDualComplexMaps

/-! # Nonzero differential signs in every degree of the transpose complex

This comparison includes the test-degree-zero cokernel. It preserves each
current representative, rather than identifying only abstract dimensions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Function

namespace ANNS.ContinuousDualComplex

variable {C : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)]
    [∀ p,ContinuousConstSMul ℂ (C p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (hd : ∀ p,(d (p+1)).comp (d p)=0)
    (s : ℕ → ℂ)

def scaledTest (p : ℕ) : C p →L[ℂ] C (p+1) := s p • d p

include hd in
theorem scaledTest_square (p : ℕ) : (scaledTest d s (p+1)).comp (scaledTest d s p)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change s (p+1) • d (p+1) (s p • d p η)=0
  rw [map_smul,show d (p+1) (d p η)=0 from congrArg (fun L : C p →L[ℂ] C (p+2) ↦ L η) (hd p),
    smul_zero,smul_zero]

theorem scaled_differential (p : ℕ) (T : Current (C := C) (p+1)) :
    differential (scaledTest d s) p T=s p • differential d p T := by
  apply ContinuousLinearMap.ext
  intro η
  change T (s p • d p η)=s p * T (d p η)
  exact T.map_smul (s p) (d p η)

variable (hs : ∀ p,s p ≠ 0)

include hs in
theorem scaled_cycles_eq (p : ℕ) : cycles (scaledTest d s) p=cycles d p := by
  cases p with
  | zero => rfl
  | succ p =>
    ext T
    change differential (scaledTest d s) p T=0 ↔ differential d p T=0
    rw [scaled_differential]
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro η
      have he := congrArg (fun L : Current (C := C) p ↦ L η) h
      change s p * differential d p T η=0 at he
      exact (mul_eq_zero.mp he).resolve_left (hs p)
    · intro h
      rw [h]
      apply ContinuousLinearMap.ext
      intro η
      exact mul_zero _

local instance instSignedContinuousDualCyclesAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance instSignedContinuousDualCyclesModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module
local instance instSignedContinuousDualScaledAdd (p : ℕ) : AddCommGroup (cycles (scaledTest d s) p) := (cycles (scaledTest d s) p).addCommGroup
local instance instSignedContinuousDualScaledModule (p : ℕ) : Module ℂ (cycles (scaledTest d s) p) := (cycles (scaledTest d s) p).module

def scaledCyclesEquiv (p : ℕ) : cycles (scaledTest d s) p ≃ₗ[ℂ] cycles d p :=
  LinearEquiv.ofEq _ _ (scaled_cycles_eq d s hs p)

theorem scaled_boundary_range (p : ℕ) :
    (boundary (scaledTest d s) (scaledTest_square d hd s) p).range.map
        (scaledCyclesEquiv d s hs p).toLinearMap=(boundary d hd p).range := by
  apply le_antisymm
  · rintro _ ⟨T,⟨S,rfl⟩,rfl⟩
    refine ⟨s p • S,?_⟩
    apply Subtype.ext
    change differential d p (s p • S)=differential (scaledTest d s) p S
    rw [map_smul,scaled_differential]
  · rintro _ ⟨S,rfl⟩
    refine ⟨boundary (scaledTest d s) (scaledTest_square d hd s) p ((s p)⁻¹ • S),⟨_,rfl⟩,?_⟩
    apply Subtype.ext
    change differential (scaledTest d s) p ((s p)⁻¹ • S)=differential d p S
    rw [scaled_differential,map_smul,smul_smul,mul_inv_cancel₀ (hs p),one_smul]

def scaledCohomologyEquiv (p : ℕ) :
    Cohomology (scaledTest d s) (scaledTest_square d hd s) p ≃ₗ[ℂ] Cohomology d hd p :=
  Submodule.Quotient.equiv _ _ (scaledCyclesEquiv d s hs p) (scaled_boundary_range d hd s hs p)

theorem scaledCohomologyEquiv_classOf (p : ℕ) (T : cycles (scaledTest d s) p) :
    scaledCohomologyEquiv d hd s hs p (classOf (scaledTest d s) (scaledTest_square d hd s) p T)=
      classOf d hd p (scaledCyclesEquiv d s hs p T) := rfl

end ANNS.ContinuousDualComplex

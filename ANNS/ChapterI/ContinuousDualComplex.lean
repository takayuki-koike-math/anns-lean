module

public import ANNS.ChapterI.DistributionExtension
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The actual transpose complex, including its zero test-degree endpoint

This common kernel/range interface applies to continuous form complexes.
Degree means test degree. There is no fictitious negative-degree test space:
all degree-zero currents are cycles, and boundaries are the actual transpose
image from degree one. Applications supply their proved square-zero identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.ContinuousDualComplex

variable {C : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] (d : ∀ p,C p →L[ℂ] C (p+1))

abbrev Current (p : ℕ) := StrongDual ℂ (C p)

def differential (p : ℕ) : Current (C := C) (p+1) →L[ℂ] Current (C := C) p :=
  Distribution.extend (d p)

def cycles : (p : ℕ) → Submodule ℂ (Current (C := C) p)
  | 0 => ⊤
  | p+1 => (differential d p).ker

local instance instContinuousDualCyclesAdd (p : ℕ) : AddCommGroup (cycles d p) := (cycles d p).addCommGroup
local instance instContinuousDualCyclesModule (p : ℕ) : Module ℂ (cycles d p) := (cycles d p).module

variable (hsq : ∀ p,(d (p+1)).comp (d p)=0)

include hsq in
theorem differential_square (p : ℕ) (T : Current (C := C) (p+2)) :
    differential d p (differential d (p+1) T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change T (d (p+1) (d p η))=0
  rw [show d (p+1) (d p η)=0 from congrArg (fun L : C p →L[ℂ] C (p+2) ↦ L η) (hsq p),map_zero]

include hsq in
theorem differential_mem_cycles (p : ℕ) (T : Current (C := C) (p+1)) :
    differential d p T ∈ cycles d p := by
  cases p with
  | zero => trivial
  | succ p => exact differential_square d hsq p T

def boundary (p : ℕ) : Current (C := C) (p+1) →ₗ[ℂ] cycles d p :=
  (differential d p).toLinearMap.codRestrict _ (differential_mem_cycles d hsq p)

abbrev Cohomology (p : ℕ) := cycles d p ⧸ (boundary d hsq p).range

def classOf (p : ℕ) : cycles d p →ₗ[ℂ] Cohomology d hsq p := (boundary d hsq p).range.mkQ

theorem classOf_surjective (p : ℕ) : Surjective (classOf d hsq p) :=
  (boundary d hsq p).range.mkQ_surjective

theorem classOf_eq_iff (p : ℕ) (S T : cycles d p) :
    classOf d hsq p S=classOf d hsq p T ↔ S-T ∈ (boundary d hsq p).range :=
  Submodule.Quotient.eq _

theorem classOf_zero_iff (p : ℕ) (T : cycles d p) : classOf d hsq p T=0 ↔
    ∃ S : Current (C := C) (p+1),differential d p S=T.val := by
  change (Submodule.Quotient.mk T : Cohomology d hsq p)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S,congrArg Subtype.val hS⟩
  · rintro ⟨S,hS⟩
    exact ⟨S,Subtype.ext hS⟩

theorem cohomology_subsingleton (p : ℕ)
    (h : ∀ T : cycles d p,∃ S : Current (C := C) (p+1),differential d p S=T.val) :
    Subsingleton (Cohomology d hsq p) := by
  have hz (c : Cohomology d hsq p) : c=0 := by
    obtain ⟨T,rfl⟩ := classOf_surjective d hsq p c
    exact (classOf_zero_iff d hsq p T).mpr (h T)
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

end ANNS.ContinuousDualComplex

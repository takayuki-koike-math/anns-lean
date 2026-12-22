module

public import ANNSUedaBridge.FormalDiscAtOrigin
public import ANNS.ChapterI.FormalLocalRing

/-! # ANNS IV.2.10. Analytic and formal coordinates at the origin -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalPrinciple.Change
variable {σ τ : Type} [Fintype σ] [Fintype τ]

open ANNS.FormalPowerSeries FormalPrinciple.Change.Tower

abbrev formalRing (r : ℕ) := MvPowerSeries (Fin r) ℂ
abbrev convergent (r : ℕ) := GermRing (Fin r)
abbrev axes (r : ℕ) := variablesIdeal (Fin r) ℂ
abbrev marked (r : ℕ) := (origin (Fin r)).ideal

theorem zero_variables (r : ℕ) :
    axes r = RingHom.ker (MvPowerSeries.constantCoeff : formalRing r →+* ℂ) :=
  variablesIdeal_eq_kernel (Fin r) ℂ

theorem maximal (r : ℕ) : IsLocalRing.maximalIdeal (formalRing r) = axes r :=
  (ANNS.ChapterI.example_5_18_maximal r).trans (zero_variables r).symm

theorem analytic_variables (r : ℕ) : marked r = RingHom.ker (value : convergent r →+* ℂ) :=
  (origin (Fin r)).kernel.symm

def jets (r n : ℕ) : (formalRing r ⧸ axes r ^ (n+1)) ≃+* (convergent r ⧸ marked r ^ (n+1)) :=
  (origin (Fin r)).finite n

theorem jets_formula (r n : ℕ) (s : formalRing r) :
    jets r n (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _
      (MvPolynomial.eval₂Hom (constants (Fin r)) variableAt (s.truncTotal (n+1))) :=
  (origin (Fin r)).finite_take n s

def convergentCompletion (r : ℕ) : formalRing r ≃+* Limit (marked r) :=
  (origin (Fin r)).series

theorem completed_jets (r n : ℕ) (s : formalRing r) :
    level (marked r) n (convergentCompletion r s) =
      jets r n (Ideal.Quotient.mk _ s) := rfl

theorem var_not_nilpotent {r : ℕ} (i : Fin r) :
    (MvPowerSeries.X i : formalRing r) ∈ axes r ∧
    ¬ IsNilpotent (MvPowerSeries.X i : formalRing r) :=
  ⟨Ideal.subset_span (mem_range_self i),by
    rw [isNilpotent_iff_eq_zero]
    intro e
    have t := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) e
    simp at t⟩

theorem nonzero (r : ℕ) (hr : 0 < r) : axes r ≠ ⊥ := by
  have b := var_not_nilpotent (⟨0,hr⟩ : Fin r)
  intro e
  rw [e,Ideal.mem_bot] at b
  exact b.2 (isNilpotent_iff_eq_zero.mpr b.1)

end FormalDisc
end
end ANNS.ChapterIV.JetTopology

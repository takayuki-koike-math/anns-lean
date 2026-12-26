module

public import ANNSUedaBridge.JetRestrictionDescent

/-! # ANNS IV.2.27, IV.2.30. Proposition IV.2.30(ii) in all degrees -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}
    (hF : Coherent F) (q : ℕ)
include hF

/-- This part of IV.2.30(ii) also holds without separatedness of the source. -/
theorem infinite_nonzero (hi : ¬ FiniteDimensional ℂ (onCenter A.I F q)) (n : ℕ) :
    jetKernel A.I F q n ≠ ⊥ := by
  intro e
  have := (proposition_2_27_target A hF q n).1
  exact hi (FiniteDimensional.of_injective (rhoLinear A.I F q n)
    (LinearMap.ker_eq_bot.mp e))

theorem infinite_witness (hi : ¬ FiniteDimensional ℂ (onCenter A.I F q)) (n : ℕ) :
    ∃ x : onCenter A.I F q, x ≠ 0 ∧ rhoLinear A.I F q n x = 0 := by
  obtain ⟨x,hx,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (infinite_nonzero A hF q hi n)
  exact ⟨x,v,hx⟩

theorem proposition_2_30_ii (hi : ¬ FiniteDimensional ℂ (onCenter A.I F q)) :
    (∀ n, LinearMap.ker (rhoLinear A.I F q n) ≠ ⊥) ∧
    (Injective (rhoHatLinear A.I F q) →
      (⨅ n, LinearMap.ker (rhoLinear A.I F q n)) = ⊥) :=
  ⟨infinite_nonzero A hF q hi,zero_intersection A hF q⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit

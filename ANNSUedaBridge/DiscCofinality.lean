module

public import ANNSUedaBridge.LocalDiscBasis

/-! # ANNS IV.1.44. Uniform shrinking over the full compact base, without shrinking the base charts. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

variable [CompactSpace X]
include h

/-- Cofinality in every open neighborhood of the *whole* zero section. -/
theorem cofinal (W : Opens (Total V)) (hw : center V ⊆ (W : Set (Total V))) :
    ∃ n,domain P (stageDisc n) ≤ W := by
  let Q : Set X → Prop := fun K => ∃ n,∀ z ∈ domain P (stageDisc n),z.proj ∈ K → z ∈ W
  have q : Q univ := by
    apply isCompact_univ.induction_on (p:=Q)
    · exact ⟨0,fun _ _ e => e.elim⟩
    · rintro S T g ⟨n,f⟩
      exact ⟨n,fun z hz hS => f z hz (g hS)⟩
    · rintro S T ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨max i j,fun z hz e => ?_⟩
      rcases e with e|e
      · exact hi z (domain_mono P (nested (le_max_left i j)) hz) e
      exact hj z (domain_mono P (nested (le_max_right i j)) hz) e
    · intro x _
      rw [nhdsWithin_univ]
      exact shrink_at P h W hw x
  obtain ⟨n,f⟩ := q
  exact ⟨n,fun z hz => f z hz (mem_univ _)⟩

theorem cofinal_above (W : Opens (Total V)) (hw : center V ⊆ (W : Set (Total V))) (i : ℕ) :
    ∃ j,i ≤ j ∧ domain P (stageDisc j) ≤ W := by
  obtain ⟨n,e⟩ := cofinal P h W hw
  exact ⟨max i n,le_max_left _ _,(domain_mono P (nested (le_max_right i n))).trans e⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology

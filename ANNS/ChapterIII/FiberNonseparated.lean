module

public import ANNS.ChapterIII.FiberTruncationLimit

/-! # ANNS III.2.207–208. Closure of zero and the infinite dimension of derived H¹. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
open Sharp OrderedCech.TopologicalComparison Kazama
variable {ρ R S : ℝ}
variable (q : Critical (adjust a u) A ρ)

attribute [local instance] oneScalars

def LimitOfBoundaries (v : Cycles P A) : Prop :=
  let _ := cycleTopology P A
  ∃ t : ℕ → Cycles P A, (∀ n, ∃ y, differential P A 0 y = (t n).val) ∧
    Tendsto t atTop (𝓝 v)

def Nonseparated (x : HOne P A) : Prop :=
  let _ := oneTopology P A
  x ≠ 0 ∧ x ∈ closure ({0} : Set (HOne P A)) ∧
    ¬ T2Space (HOne P A) ∧ ¬ FiniteDimensional ℂ (HOne P A)

theorem limit_boundary : LimitOfBoundaries P (criticalCycle P u h r p q) :=
  ⟨truncCycle P u h r p q,trunc_boundary P u h r p q,convergence P u h r p q⟩

variable [Countable P.I]

theorem nonseparated_of_limit {v : Cycles P A} (l : LimitOfBoundaries P v)
    (k : project P A v ≠ 0) : Nonseparated P (project P A v) := by
  obtain ⟨t,b,c⟩ := l
  have d : ∀ n, project P A (t n) = 0 :=
    fun n => (Scalar.classMap_zero P.total (complex P) (patch_cover P A) (t n)).mpr (b n)
  exact ⟨k,Scalar.in_closure P.total (complex P) (patch_cover P A) (t := t) (z := v) c d,
    Scalar.nonclosed P.total (complex P) (patch_cover P A) (t := t) (z := v) c d k⟩

omit [Countable P.I] in
theorem project_critical :
    project P A (criticalCycle P u h r p q) = criticalClass P u h r p q :=
  project_apply P u h r p (q.hol B (adjust_closed p.closed u) r)

theorem critical_nonseparated (k : criticalClass P u h r p q ≠ 0) :
    Nonseparated P (criticalClass P u h r p q) := by
  rw [← project_critical P u h r p q] at k ⊢
  exact nonseparated_of_limit P (v := criticalCycle P u h r p q) (limit_boundary P u h r p q) k

theorem restricted_nonseparated (s : Radial D) (d : D ≤ A)
    (k : restrictOne P d (criticalClass P u h r p q) ≠ 0) :
    Nonseparated P (restrictOne P d (criticalClass P u h r p q)) := by
  rw [critical_restrict P u h r p q s d] at k ⊢
  exact critical_nonseparated P u h s p (q.restrict d) k

end ANNS.ChapterIII.FiberExpansion.Line


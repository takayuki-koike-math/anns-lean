module

public import ANNS.ChapterIII.FiberFiniteCocycle
public import ANNS.ChapterIII.FiberLineTopology

/-! # ANNS III.2.207–208. Explicit finite coboundary truncations converge in the actual cycle space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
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

abbrev truncCycle (N : ℕ) : Cycles P A :=
  toCycle P u h r p (finite_cocycle B A (adjust_closed p.closed u) q.weight (Finset.range N))

abbrev criticalCycle : Cycles P A :=
  toCycle P u h r p (q.hol B (adjust_closed p.closed u) r)

theorem trunc_boundary (N : ℕ) :
    ∃ v, differential P A 0 v = (truncCycle P u h r p q N).val :=
  (write_boundary P u h r p (finite_hol B A (adjust a u) q.weight (Finset.range N))).mpr
    (finite_exact B A _ _ _)

theorem trunc_zero (N : ℕ) : project P A (truncCycle P u h r p q N) = 0 :=
  (first_zero P u h r p (finite_cocycle B A (adjust_closed p.closed u) q.weight (Finset.range N))).mpr
    (finite_exact B A _ _ _)

omit [T2Space X] [SecondCountableTopology X] in
theorem coord_continuous (i j : P.I) :
    Continuous (fun z : ↥(patch P A i ⊓ patch P A j) => coord P u i z.val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (coord_good P u z.property.1.2).continuousAt.comp continuous_subtypeVal.continuousAt

theorem edge_convergence (i j : P.I) :
    Tendsto (fun N => Scalar.edgeFunction P.total (complex P)
      (truncCycle P u h r p q N).val i j) atTop
      (𝓝 (Scalar.edgeFunction P.total (complex P) (criticalCycle P u h r p q).val i j)) := by
  refine q.ok.compact_open r (adjust a u) (base := fun z => z.val.proj) (i := i) (j := j)
    (coord_continuous P u i j) (fun z => ⟨z.property.1.2,z.property.2.2⟩)
    (fun z => coord_patch P u h r p z.property.1) ?_ ?_
  · exact fun N z => read_write_one P u h r p (finite_hol B A (adjust a u) q.weight
      (Finset.range N)) i j z
  exact fun z => read_write_one P u h r p (q.ok.pairwise r B (adjust a u)) i j z

theorem convergence :
    let _ := cycleTopology P A
    Tendsto (truncCycle P u h r p q) atTop (𝓝 (criticalCycle P u h r p q)) :=
  Scalar.cycle_limit P.total (complex P) (t := truncCycle P u h r p q)
    (v := criticalCycle P u h r p q) (edge_convergence P u h r p q)

end ANNS.ChapterIII.FiberExpansion.Line


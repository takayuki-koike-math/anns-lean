module

public import ANNS.ChapterIII.LineHessian
public import ANNS.ChapterIII.LogNormBranch
public import ANNS.ChapterIII.AtlasPluriharmonicAlgebra
public import ANNS.ChapterIII.PshAtlasSigns
public import ANNS.ChapterIII.StrictAtlas

/-! # ANNS III.2.104. Change of weight on overlapping frames (p.458) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

open Plurisubharmonic Strict

open Pluriharmonic.Punctured

theorem weight_shift :
    A.PluriharmonicOn (fun y ↦ ((h.weight b y - h.weight a y : ℝ) : ℂ))
      ((a.base : Set X) ∩ b.base) := by
  intro y hy
  let g := a.coefficient b 0 0
  have hn : g y ∈ Pluriharmonic.Punctured.domain := coeff_ne a b hy.1 hy.2
  have hg : A.Good g y := a.coefficient_good b 0 0 hy.1 hy.2
  have hr := (hg.postcomp (branch_analytic hn)).real_pluri
  apply (hr.smul (-2)).congr
  filter_upwards [a.base.isOpen.eventually_mem hy.1,b.base.isOpen.eventually_mem hy.2]
    with z ha hb
  have he : g z ∈ Pluriharmonic.Punctured.domain := coeff_ne a b ha hb
  rw [Pi.smul_apply,smul_eq_mul,Function.comp_apply,← branch_real hn he,
    h.weight_change a b ha hb,Real.log_pow]
  change -2 * (Real.log ‖g z‖ : ℂ) =
    ((h.weight a z - ↑(2:ℕ) * Real.log ‖g z‖ - h.weight a z : ℝ) : ℂ)
  push_cast
  ring

theorem shifts_psh :
    A.PshOn (Plane.ofReal (h.weight b - h.weight a)) ((a.base : Set X) ∩ b.base) ∧
    A.PshOn (Plane.ofReal (-(h.weight b - h.weight a))) ((a.base : Set X) ∩ b.base) :=
  (Atlas.lemma_2_84 (a.base.isOpen.inter b.base.isOpen)).mp (h.weight_shift a b)

end Metric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.NadelGrowth
public import ANNS.ChapterIII.JensenAtlas
public import ANNS.ChapterIII.PshExhaustion
public import ANNS.ChapterIII.SingularHormanderTheorem

/-! # ANNS III.2.135. Smooth plurisubharmonic damping on any exhaustion -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

structure Damping (A : Atlas X) (u : X → ℝ) : Prop where
  cont : Continuous u
  smooth : ∀ a : Chart X, A.Admits a → ContDiffOn ℝ ∞ (u ∘ a.e.symm) a.e.target
  psh : A.PshOn (Plane.ofReal u) univ

theorem convex (a : Shape χ) :
    ConvexOn ℝ univ χ :=
  convexOn_of_deriv2_nonneg' convex_univ (a.smooth.differentiable (by simp)).differentiableOn
    (((a.smooth.of_le (show 1 + 1 ≤ (∞ : WithTop ℕ∞) from by norm_num)).deriv').differentiable
      one_ne_zero).differentiableOn (fun x _ => (a.second x).le)

theorem convex_shift (a : Shape χ) (c : ℝ) :
    ConvexOn ℝ univ (fun t => χ (t+c)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ i j hi hj hij
  have e : i • x + j • y + c = i • (x+c) + j • (y+c) := by
    simp only [smul_eq_mul]
    linear_combination -c * hij
  change χ (i • x + j • y + c) ≤ _
  rw [e]
  exact (convex a).2 (mem_univ _) (mem_univ _) hi hj hij

theorem damp (hφ : Fundamental.Metric.PshExhaustion A φ) (a : Shape χ) (c : ℝ) :
    Damping A (fun x => χ (φ x+c)) := by
  refine ⟨a.smooth.continuous.comp (hφ.continuous.add continuous_const),?_,?_⟩
  · rintro ⟨m,d⟩ hd y hy
    exact (a.smooth.contDiffAt.comp y ((hφ.coord_smooth hd hy).add contDiffAt_const)).contDiffWithinAt
  · have m : Monotone (fun t => χ (t+c)) :=
      fun _ _ h => a.monotone (add_le_add_left h c)
    have he : (Jensen.extend (fun t => χ (t+c)) ∘ Plane.ofReal φ) =
        Plane.ofReal (fun x => χ (φ x+c)) := funext fun _ => Jensen.extend_coe _ _
    rw [← he]
    exact hφ.psh.convex_scalar isOpen_univ (convex_shift a c) m

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.NadelSmoothDamping

/-! # ANNS III.2.135. A uniform smooth twist of the entire regularization sequence -/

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

open Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
variable {v : X → ℝ} (a : Damping A v)

theorem damp_matrix (d : P.Display) (z : d.domain) :
    curvatureMatrix (dampMetric h a) d z =
      curvatureMatrix h d z + Strict.matrix (v ∘ d.e.symm) z := by
  have hi := d.domain.isOpen.mem_nhds z.property
  have e : (dampMetric h a).weight d ∘ d.e.symm =ᶠ[𝓝 z.val]
      (h.weight d ∘ d.e.symm) + (v ∘ d.e.symm) := by
    filter_upwards [hi] with w hw
    exact damp_weight h a d (d.from_domain hw)
  rw [curvature_levi,curvature_levi,same_hessian e]
  exact matrix_add (((h.smooth_weight d).contDiffAt hi).of_le (by simp))
    (((a.local_smooth d).contDiffAt hi).of_le (by simp))

include a in
theorem added_positive (d : P.Display) (z : d.domain) :
    (Strict.matrix (v ∘ d.e.symm) z).PosSemidef := by
  have hp : Psh d.domain (Plane.ofReal (v ∘ d.e.symm)) :=
    (psh_coords d.admitted a.psh).mono (fun _ hz => ⟨hz.1,trivial⟩)
  exact (proposition_2_81 d.domain.isOpen ((a.local_smooth d).of_le (by simp))).mp hp z z.property

theorem damp_lower (hl : SmoothCurvatureLower g h ε) :
    SmoothCurvatureLower g (dampMetric h a) ε := by
  intro x
  rw [centralCurvature,damp_matrix,add_sub_right_comm]
  exact (hl x).add (added_positive a _ _)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {F : ℕ → P.Metric} {δ : ℕ → X → ℝ}

theorem damp_regularizes (hF : Regularizes g s ε F δ) :
    Regularizes g (twist a s) ε (fun i => dampMetric (F i) a) δ := by
  refine ⟨⟨?_,?_⟩,hF.loss,fun i => damp_lower g (F i) a (hF.lower i)⟩
  · intro i j hij x
    rw [damp_ratio]
    exact hF.increases.mono hij x
  · filter_upwards [hF.increases.limit] with x hx
    simp only [damp_ratio,damp_limit]
    exact hx

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

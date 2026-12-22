module

public import ANNS.ChapterIII.SingularMetricEquality
public import ANNS.ChapterIII.MollifiedMatrixBound

/-! # ANNS III.2.112. Framewise regularization and preservation of a constant curvature bound -/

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

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


open Plurisubharmonic.PotentialCurrent Plurisubharmonic.Representation
open Atlas.Potential
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)
variable {U W : Opens X} {c : Chart X}
set_option backward.defeqAttrib.useBackward true

open Mollifier
open _root_.Metric

variable (hp : h.Semipositive)
    {z : H a.dim} {r R : ℝ}

def mollified (z : H a.dim) (r R : ℝ) (j : ℕ) : H a.dim → ℝ :=
  Mollifier.smooth (radius ((R-r)/2) j)
    ((closedBall z R).indicator (h.weight a ∘ a.e.symm))

theorem mollified_bound {B : H a.dim → ℝ}
    (hb : DominatesTrace a.domain (h.weight a ∘ a.e.symm) B)
    (hr : r < R) (hs : closedBall z R ⊆ a.domain) :
    Regularizes (ball z r) (h.weight a ∘ a.e.symm) (h.pshWeight a hp ∘ a.e.symm)
      B (h.mollified a z r R) :=
  smaller_ball (h.local_L1 a)
    ((h.represents_weight a hp).coords h a a.admitted le_rfl (fun _ hx ↦ a.source hx)) hb hr hs

theorem regularization (hr : r < R) (hs : closedBall z R ⊆ a.domain) :
    Regularizes (ball z r) (h.weight a ∘ a.e.symm) (h.pshWeight a hp ∘ a.e.symm)
      0 (h.mollified a z r R) :=
  h.mollified_bound a hp (zero_bound.mpr (hp a)) hr hs

theorem constant_lower {M : OneOne.Mat a.dim}
    (hm : M.PosSemidef) (hb : DominatesTrace a.domain (h.weight a ∘ a.e.symm)
      (fun v ↦ (OneOne.h M v v).re))
    (hr : r < R) (hs : closedBall z R ⊆ a.domain)
    (j : ℕ) {y : H a.dim} (hy : y ∈ ball z r) :
    (Levi.hessian (Hypersurface.lift (h.mollified a z r R j)) y - M).PosSemidef := by
  have hn := hb.nonnegative (fun v ↦ (Complex.le_def.mp (OneOne.h_semidef hm v)).1)
  obtain ⟨u,hu⟩ := (weak_iff (h.local_L1 a)).mp hn
  exact (smaller_ball (h.local_L1 a) hu hb hr hs).matrix_bound hm j hy

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

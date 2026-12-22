module

public import ANNS.ChapterIII.CanonicalCurrentDensity
public import ANNS.ChapterIII.IntrinsicEigenvalues
public import ANNS.ChapterIII.WeightCurvature
public import ANNS.ChapterIII.RealizeBidegree

/-! # ANNS III.2.109. Recovering the Hermitian matrix of iΘ from the actual Chern curvature -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

open Fundamental
open scoped Matrix

def curvatureMatrix (a : P.Display) (z : H a.dim) : OneOne.Mat a.dim :=
  Fundamental.read (Bidegree.evaluate a.domain z (Complex.I • h.lineTheta a))

theorem curvature_pp (a : P.Display) (z : a.domain) :
    ppForm singleRow (curvatureMatrix h a z) =
      Bidegree.evaluate a.domain z (Complex.I • h.lineTheta a) := by
  apply recover11
  rw [map_smul]
  exact type_smul _ (evaluate_type (h.lineTheta_type a) z.property)

set_option maxHeartbeats 320000 in
theorem curvature_hermitian (a : P.Display) (z : a.domain) :
    (curvatureMatrix h a z).IsHermitian := by
  apply (formula_95_real _).mp
  rw [curvature_pp,← evaluate_bar]
  have he := h.lineTheta_real a
  change barField (barScalar a.domain) (Complex.I • h.lineTheta a) = Complex.I • h.lineTheta a at he
  rw [he]

theorem positive_curvature_iff (a : P.Display) :
    h.PositiveCurvature a ↔ ∀ z : a.domain, (curvatureMatrix h a z).PosDef := by
  refine ⟨fun hp z ↦ ?_,fun hp z hz ↦ ?_⟩
  · rw [← positive_iff,curvature_pp]
    exact hp z z.property
  rw [← curvature_pp h a ⟨z,hz⟩,positive_iff]
  exact hp ⟨z,hz⟩

theorem curvature_smooth (a : P.Display) (z : H a.dim) (hz : z ∈ a.domain) :
    NormalCoordinates.Smooth (curvatureMatrix h a) z :=
  read_smooth fun d ↦
    (smooth_coordinate (Complex.I • h.lineTheta a) d).contDiffAt (a.domain.isOpen.mem_nhds hz)

def displayEigen (a : P.Display) (z : a.domain) (i : Fin a.dim) : ℝ :=
  eigen ((a.baseMetric g).pos z z.property) (curvature_hermitian h a z) i

theorem displayEigen_mono (a : P.Display) (z : a.domain) :
    Monotone (displayEigen g h a z) := eigen_mono ((a.baseMetric g).pos z z.property) (curvature_hermitian h a z)

theorem displayEigen_positive (a : P.Display) (hp : h.PositiveCurvature a)
    (z : a.domain) (i : Fin a.dim) : 0 < displayEigen g h a z i :=
  eigen_positive ((a.baseMetric g).pos z z.property) ((positive_curvature_iff h a).mp hp z) i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.RealAnyOverlap
public import ANNS.ChapterIII.PositiveFundamental
public import ANNS.ChapterIII.MetricExteriorAgreement
public import ANNS.ChapterIII.MatrixInertia

/-! # ANNS III.2.26. Positivity is invariant under changing both the chart and the frame -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open Fundamental

theorem positive_back {m n : ℕ} (he : n = m)
    (J : Matrix (Fin n) (Fin m) ℂ) (K : Matrix (Fin m) (Fin n) ℂ)
    (hi : K * J = 1) {w : Alg n} (hw : Positive w) :
    Positive (Bidegree.back J w) := by
  subst m
  have hd : J.det ≠ 0 := by
    intro hj
    have h := congrArg Matrix.det hi
    rw [Matrix.det_mul,hj,mul_zero,Matrix.det_one] at h
    exact zero_ne_one h
  have hp := hw.read_pos
  rw [← hw.recover,back_oneOne,positive_iff]
  exact (Sylvester.posDef_pull _ hd).mpr hp

variable {P}

theorem positive_overlap (v : P.RealForms U k) (a b : P.Display)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U)
    (c : ℂ) (hp : Fundamental.Positive (c • realAt v b x)) :
    Fundamental.Positive (c • realAt v a x) := by
  have he : b.dim = a.dim :=
    (Atlas.dim_eq b.admitted (b.source hb)).symm.trans (Atlas.dim_eq a.admitted (a.source ha))
  have hj : Jacobian.hol (b.coords a) (b.e x) * Jacobian.hol (a.coords b) (a.e x) = 1 :=
    (Tangent.jacobian_cocycle a.admitted b.admitted a.admitted (a.source ha) (b.source hb)
      (a.source ha)).symm.trans (a.coords_self ha)
  rw [realAt_overlap v a b ha hb hu,← map_smul]
  exact positive_back he _ _ hj hp

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry

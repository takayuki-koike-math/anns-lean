module

public import ANNS.ChapterIII.DolbeaultCoefficientChart

/-! # ANNS III.2.115. Continuous point evaluations in any frame, including on overlaps -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

variable (a b : P.Display) (p q : ℕ)

theorem point_formula (f : Coeff a p q) (hx : x ∈ a.base) (i : Fin r) :
    Form.point ((frameCoeffs a p q).symm f) a x i =
      ∑ J, ∑ K, (f i J K).val (a.e x) • monomial J K := by
  change Form.point (unpack a p q f) _ _ _ = _
  rw [Form.point_eq _ _ le_rfl hx,unpack_val,Display.atPoint,column,writeCoeffs]
  simp only [map_sum,evaluate_basic]

theorem point_same (hx : x ∈ a.base) (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ) :
    Continuous (fun f : Coeff a p q ↦ d (Form.point ((frameCoeffs a p q).symm f) a x i)) := by
  simp only [point_formula _ _ _ _ hx,map_sum,map_smul]
  apply continuous_finsetSum
  intro J _
  apply continuous_finsetSum
  intro K _
  have ht : Continuous (fun f : Coeff a p q ↦ f i J K) :=
    (continuous_apply K).comp ((continuous_apply J).comp (continuous_apply i))
  exact ((evaluation a.domain.isOpen (openCompactCover a.domain.isOpen) _ (a.to_domain hx)
    ).continuous.comp ht).smul continuous_const

theorem point_any (hx : x ∈ a.base) (hy : x ∈ b.base) (i : Fin r) (d : Alg b.dim →ₗ[ℂ] ℂ) :
    Continuous (fun f : Coeff a p q ↦ d (Form.point ((frameCoeffs a p q).symm f) b x i)) := by
  simp only [Form.point_change _ b a hy hx hx,map_sum,map_smul]
  apply continuous_finsetSum
  intro j _
  exact (continuous_const (y := b.coefficient a i j x)).smul (point_same a p q hx j
    (d.comp (Bidegree.back (Jacobian.hol (b.coords a) (b.e x))).toLinearMap))

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

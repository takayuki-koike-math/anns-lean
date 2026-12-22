module

public import ANNS.ChapterIII.ContinuousLineSpectrum
public import ANNS.ChapterIII.DiagonalGramEstimate
public import ANNS.ChapterIII.CurvatureEigenExercise

/-! # ANNS III.2.109. The continuous least q-sum in arbitrary holomorphic coordinates -/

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

def gammaSum (e : q ≤ n) (x : X) : ℝ := firstSum (eigenvalue g h x) e

theorem continuous_gammaSum (e : q ≤ n) :
    Continuous (gammaSum g h e) :=
  continuous_finsetSum Finset.univ fun (i : Fin q) _ ↦ continuous_eigenvalue g h (i.castLE e)

theorem gammaSum_positive (hp : ∀ a, h.PositiveCurvature a)
    (e : q ≤ n) (hq : 0 < q) (x : X) : 0 < gammaSum g h e x :=
  firstSum_pos e hq (positive_eigenvalue g h hp x)

theorem gammaSum_chart (e : q ≤ n) (a : P.Display) (z : a.domain) :
    gammaSum g h e (a.e.symm z) =
      firstSum (displayEigen g h a z) (e.trans (dim_target a.admitted z.property.1 b).ge) := by
  unfold gammaSum firstSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eigenvalue_chart]
  rfl

theorem displayed_lower (a : P.Inside U) (z : a.val.domain) (e : q ≤ a.val.dim)
    (v : Coeff a.val.dim 1) (hv : ofType a.val.dim q (v 0)) :
    let G := (a.val.baseMetric g).m z
    let M := evalM z 1 (h.M a.val)
    (firstSum (displayEigen g h a.val z) e : ℂ) * fiber G M v v ≤
      fiber G M (fiberA G (thetaValue h a z) v) v := by
  dsimp only
  let hg := (a.val.baseMetric g).pos _ z.property
  let hr := curvature_hermitian h a.val z
  let d := increasingFrame hg hr
  have hd : d.γ = displayEigen g h a.val z := increasing_values hg hr
  simp only [fiber,Fin.sum_univ_one,line_apply,normal_gram d.unit,d.normalized,hd]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (top_diagonal_lower e (displayEigen_mono g h a.val z)
    (back_type d.B hv)) (h.eval_posDef a.val z).diag_pos.le

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

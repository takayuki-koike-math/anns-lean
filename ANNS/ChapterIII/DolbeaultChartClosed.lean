module

public import ANNS.ChapterIII.DolbeaultChartRange
public import ANNS.ChapterIII.DolbeaultCoefficientEvaluation

/-! # ANNS III.2.115. The matching equations are closed in the product of Fréchet spaces -/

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

namespace Cover
variable (C : Cover P) (p q : ℕ)

theorem closed_eq {Y : Type} [TopologicalSpace Y] {k : ℕ} (f g : Y → Alg k)
    (hf : ∀ d : Alg k →ₗ[ℂ] ℂ,Continuous (fun y ↦ d (f y)))
    (hg : ∀ d : Alg k →ₗ[ℂ] ℂ,Continuous (fun y ↦ d (g y))) :
    IsClosed {y | f y = g y} := by
  have eq : {y | f y = g y} = {y | ∀ d : Alg k →ₗ[ℂ] ℂ,d (f y) = d (g y)} := by
    ext y
    refine ⟨fun hy d ↦ congrArg d hy,fun hy ↦ (exteriorBasis k).repr.injective ?_⟩
    exact Finsupp.ext fun i ↦ hy ((exteriorBasis k).coord i)
  rw [eq,ofPred_forall]
  exact isClosed_iInter fun d ↦ isClosed_eq (hf d) (hg d)

theorem chart_continuous (j : C.I) (hx : x ∈ (C.chart j).base)
    (a : P.Display) (ha : x ∈ a.base) (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ) :
    Continuous (fun f : C.Family p q ↦ d (Form.point (C.chartForm p q f j) a x i)) :=
  (point_any (C.chart j) a p q hx ha i d).comp (continuous_apply j)

theorem range_closed : IsClosed (LinearMap.range (C.record p q) : Set (C.Family p q)) := by
  rw [show (LinearMap.range (C.record p q) : Set (C.Family p q)) =
    {f | C.Matches p q f} from Set.ext (C.range_iff p q)]
  unfold Matches
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun hj ↦ isClosed_iInter fun hk ↦ isClosed_iInter fun a ↦
    isClosed_iInter fun ha ↦ isClosed_iInter fun i ↦ ?_
  exact closed_eq _ _ (C.chart_continuous p q j hj a ha i)
    (C.chart_continuous p q k hk a ha i)

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

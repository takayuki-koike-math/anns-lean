module

public import ANNS.ChapterIII.TangentJacobian
public import ANNS.ChapterIII.ChartDerivatives
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # ANNS III.2.9. Restriction to the (1,0) subspace and the maximal-rank test -/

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

open Jacobian

theorem rank_iff {f : H n → H m} (z : H n) :
    (hol f z).rank = n ↔ Function.Injective (fderiv ℂ f z) := by
  have he : (hol f z).mulVec = (fderiv ℂ f z : H n → H m) := funext (hol_mulVec f z)
  rw [← he,Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Matrix.finrank_span_range_col,Fintype.card_fin,eq_comm]

theorem type10_iff {f : H n → H m} {z : H n} (hf : DifferentiableAt ℂ f z) :
    InjOn (complexified f z) (T10 n) ↔ Function.Injective (fderiv ℂ f z) := by
  constructor
  · intro hi u v he
    have hm (w : H n) : partialZ w ∈ T10 n := by
      exact (T10 n).smul_mem _ (to10 n w).property
    have ht := hi (hm u) (hm v) (by rw [complexified_hol_z hf,complexified_hol_z hf,he])
    simpa only [dz_partialZ] using congrArg dz ht
  · intro hi u hu v hv he
    rw [in_z hu,in_z hv,complexified_hol_z hf,complexified_hol_z hf] at he
    have hh : fderiv ℂ f z (dz u) = fderiv ℂ f z (dz v) := by
      simpa only [dz_partialZ] using congrArg dz he
    exact (in_z hu).trans ((congrArg partialZ (hi hh)).trans (in_z hv).symm)

theorem Chart.RegularAt.type10_iff_rank {a : Chart X} {b : Chart Y} {F : X → Y} {x : X}
    (hf : Chart.RegularAt a b F x) :
    InjOn (complexified (a.coord b F) (a.e x)) (T10 a.dim) ↔
      (hol (a.coord b F) (a.e x)).rank = a.dim :=
  (type10_iff hf.2.differentiableAt).trans (rank_iff _).symm

end ANNS.ChapterIII.ComplexGeometry

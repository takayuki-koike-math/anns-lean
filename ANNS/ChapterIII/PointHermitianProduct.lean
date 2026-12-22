module

public import ANNS.ChapterIII.StarDifferentials

/-! # ANNS III.2.105. The smooth scalar pointwise pairing and its Hermitian symmetry -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

/-- Intrinsic Hermitian product of arbitrary smooth forms, linear in the first argument. -/
def point (g : Fundamental.Metric b) (h : P.Metric) (u v : P.MixedForm ⊤) :=
  value g (h.pair (starE g P ⊤ u) v)

theorem point_chart (u v : P.MixedForm ⊤) (a : P.Inside ⊤) {y : X} (hy : y ∈ a.val.base) :
    point g h u v y = pointPair g h u v a ⟨_,a.val.to_domain hy⟩ :=
  (value_eq g _ a hy).trans (pair_quotient g h u v a ⟨_,a.val.to_domain hy⟩)

theorem point_at (u v : P.MixedForm ⊤) (a : P.Inside ⊤) (z : a.val.domain) :
    point g h u v (a.val.e.symm z) = pointPair g h u v a z :=
  (value_chart g _ a z.property).trans (pair_quotient g h u v a z)

theorem point_continuous (u v : P.MixedForm ⊤) : Continuous (point g h u v) :=
  value_continuous _ _

theorem point_ge (u : P.MixedForm ⊤) (y : X) : 0 ≤ point g h u u y := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  rw [point_chart g h _ _ a ha]
  exact point_nonneg _ _ _ _ _

theorem point_symm (u v : P.MixedForm ⊤) (y : X) :
    point g h u v y = conj (point g h v u y) := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  rw [point_chart g h _ _ a ha,point_chart g h _ _ a ha]
  have hm (i j) : evalM z r (h.M a.val) i j = conj (evalM z r (h.M a.val) j i) := by
    exact ((h.eval_hermitian a.val z).apply i j).symm
  simp only [pointPair,fiber,map_sum,map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ (· * ·) (hm i j) (metricGram_symm
    ((a.val.baseMetric g).pos _ z.property) _ _)

theorem point_add (u v w : P.MixedForm ⊤) (y : X) :
    point g h (u+v) w y = point g h u w y + point g h v w y := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  simp only [point,value_eq g _ a ha,localDensity,quotient,map_add,Metric.pair]
  change density _ (Bidegree.evaluate _ _ (pairing _ ((starE g P ⊤ u).val a +
    (starE g P ⊤ v).val a) (w.val a))) / _ = _
  rw [contracted_add,map_add,map_add,add_div]

theorem point_smul (u v : P.MixedForm ⊤) (c : ℂ) (y : X) :
    point g h (c • u) v y = c * point g h u v y := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  simp only [point,value_eq g _ a ha,localDensity,quotient,map_smul,Metric.pair]
  change density _ (Bidegree.evaluate _ _ (pairing _ (c • (starE g P ⊤ u).val a)
    (v.val a))) / _ = _
  rw [contracted_scale,map_smul,map_smul,smul_eq_mul,mul_div_assoc]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

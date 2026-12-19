module

public import ANNS.ChapterIII.PartitionCutoff

/-! # ANNS III.2.107. Multiplication on L² commutes with finite partitions -/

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

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

set_option backward.defeqAttrib.useBackward true

theorem tests_ext {u v : Tests P p q}
    (he : ∀ x, atFibre g h p q x u = atFibre g h p q x v) : u = v := by
  apply (embed_injective g h p q)
  rw [← sub_eq_zero,← _root_.map_sub (embed g h p q) u v,← norm_eq_zero,← sq_eq_zero_iff,
    ← (embed_square g h (u-v)).2]
  have hh (x : X) : ‖atFibre g h p q x (u-v)‖ ^ 2 = 0 := by
    rw [_root_.map_sub (atFibre g h p q x) u v,he,sub_self,norm_zero]
    norm_num
  simp only [hh,integral_zero]

theorem scalar_sum {ι : Type} [Fintype ι] (p q : ℕ) (φ : Multiplier P) (ψ : ι → Multiplier P)
    (he : ∀ x, φ.val x = ∑ i,(ψ i).val x) :
    scalarMap g h φ p q = ∑ i, scalarMap g h (ψ i) p q := by
  apply ContinuousLinearMap.ext
  intro v
  refine (embed_dense g h p q).induction_on v (isClosed_eq
    (scalarMap g h φ p q).continuous (ContinuousLinearMap.continuous _)) ?_
  intro u
  simp only [sum_apply,scalarMap_apply,← map_sum]
  apply congrArg (embed g h p q)
  exact tests_ext g h fun x ↦ by simp only [map_sum,scalarTest_point,he,Finset.sum_smul]

open WithLp
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem both_sum {ι : Type} [Fintype ι] {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (M : ι → F →L[ℂ] F) (N : ι → G →L[ℂ] G) :
    both (∑ i,M i) (∑ i,N i) = ∑ i, both (M i) (N i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (prodContinuousLinearEquiv 2 ℂ F G).injective
  rw [sum_apply,map_sum]
  simp only [both_apply,sum_apply]
  change (∑ i,M i x.ofLp.1,∑ i,N i x.ofLp.2) = ∑ i,(M i x.ofLp.1,N i x.ofLp.2)
  ext <;> simp only [Prod.fst_sum,Prod.snd_sum]

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry

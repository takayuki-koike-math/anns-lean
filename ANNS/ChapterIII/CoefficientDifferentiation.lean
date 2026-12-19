module

public import ANNS.ChapterIII.SmoothStarAction

/-! # ANNS III.2.105. Expressing differentiated forms by partial derivatives of scalar components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


theorem component_eval (u : Local U) (l : Alg n →ₗ[ℂ] ℂ) (z : H n) :
    (Bidegree.component l u).val z = l (evaluate U z u) :=
  sample_component ((LinearMap.proj z).comp (smoothScalars U).subtype) l u

def afterLetter (l : Alg n →ₗ[ℂ] ℂ) (s : Side) (i : Fin n) :=
  l.comp (LinearMap.mulLeft ℂ (basisGen s i))

theorem component_derived (u : Local U) (s : Side) (l : Alg n →ₗ[ℂ] ℂ) :
    Bidegree.component l (onForms U s u) =
      ∑ i, partialOp (direction U) s i (Bidegree.component (afterLetter l s i) u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [onForms,derivative,derive_simple,map_sum,component_pure,map_smul,afterLetter,
      LinearMap.comp_apply,LinearMap.mulLeft_apply]
  | add v w hv hw => simp only [map_add,hv,hw,Finset.sum_add_distrib]

theorem apply_derived (u : Local U) (s : Side) (l : Alg n →ₗ[ℂ] ℂ) (z : H n) :
    l (evaluate U z (onForms U s u)) = ∑ i,
      (partialOp (direction U) s i (Bidegree.component (afterLetter l s i) u)).val z := by
  rw [← component_eval,component_derived]
  exact map_sum ((LinearMap.proj z).comp (smoothScalars U).subtype) _ _

theorem component_d (u : Local U) (l : Alg n →ₗ[ℂ] ℂ) (z : H n) :
    l (evaluate U z (d (direction U) u)) =
      l (evaluate U z (onForms U .hol u)) + l (evaluate U z (onForms U .anti u)) := by
  simp only [d,LinearMap.add_apply,map_add]

end ANNS.ChapterIII.Bidegree.FiberHodge

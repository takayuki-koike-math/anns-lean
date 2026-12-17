module

public import ANNS.ChapterIII.LineHessian

/-! # ANNS III.2.23. Descent of local positive functions on a cover by holomorphic line frames -/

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

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

variable {ι : Type}

structure NormData (L : Presentation A V 1) (ι : Type) where
  chart : ι → L.Display
  value : ι → X → ℝ
  cover : ∀ x, ∃ i, x ∈ (chart i).base
  pos : ∀ i x, x ∈ (chart i).base → 0 < value i x
  smooth : ∀ i, ContDiffOn ℝ ∞ (value i ∘ (chart i).e.symm) (chart i).domain
  change : ∀ i j x, x ∈ (chart i).base → x ∈ (chart j).base →
    value j x = ‖(chart i).coefficient (chart j) 0 0 x‖ ^ 2 * value i x

namespace NormData

variable (d : NormData L ι)

def pair (i : ι) (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ where
  toFun u := {
    toFun v := (d.chart i).frame.read x u 0 * conj ((d.chart i).frame.read x v 0) *
      (d.value i x : ℂ)
    map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
    map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul]; ring }
  map_add' := by
    intros
    ext1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,Pi.add_apply]
    ring
  map_smul' := by
    intros
    ext1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

theorem pair_eq (i : ι) (x : X) (u v : V x) : d.pair i x u v =
    (d.chart i).frame.read x u 0 * conj ((d.chart i).frame.read x v 0) * d.value i x := rfl

theorem pair_change (i j : ι) (hi : x ∈ (d.chart i).base) (hj : x ∈ (d.chart j).base)
    (u v : V x) : d.pair i x u v = d.pair j x u v := by
  rw [d.pair_eq,d.pair_eq,d.change i j _ hi hj,
    (d.chart i).coefficient_formula _ hj u 0,(d.chart i).coefficient_formula _ hj v 0,
    Fin.sum_univ_one,Fin.sum_univ_one,map_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj']
  ring

theorem pair_diag (i : ι) (x : X) (v : V x) :
    d.pair i x v v = ((‖(d.chart i).frame.read x v 0‖ ^ 2 * d.value i x : ℝ) : ℂ) := by
  rw [d.pair_eq,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]

end NormData

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry

module

public import ANNS.ChapterIII.WeightedPrincipalSymbol

/-! # ANNS III.2.107. Matrix elements of the real principal symbol and its conjugate transpose -/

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

namespace Window

variable (W : Window a) {l : ℕ}

theorem direct (t : Side) (d : RealSlot a.val.dim) (i : Slot a.val.dim r p q)
    (v : Tests P k l) (z : a.val.domain) :
    conj (W.contract (fun j ↦ W.coeff g h t d j i) v z) = (factor g a.val.e z : ℂ) *
      entry g h a z (wedgeDir t d (values (W.small.test i).val a z)) (values v.val a z) := by
  rw [contract,map_sum,← expand_test a z v,entry_vector',Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul,W.coeff_in g h _ _ _ _ z.property,starRingEnd_self_apply,
    W.small.test_values,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,amplitude]
  let x := a.val.e.symm z
  rw [show coordRead W.big j v z = (W.big.val x : ℂ) * coord j (values v.val a z) from rfl,
    map_mul,Complex.conj_ofReal]
  linear_combination (factor g a.val.e z : ℂ) * conj (coord j (values v.val a z)) *
    entry g h a z (wedgeDir t d (unit i)) (unit j) * W.recover x

theorem reverse (t : Side) (d : RealSlot a.val.dim) (j : Slot a.val.dim r k l)
    (u : Tests P p q) (z : a.val.domain) :
    W.contract (fun i ↦ (W.coeff g h t d j i).bar) u z = (factor g a.val.e z : ℂ) *
      entry g h a z (wedgeDir t d (values u.val a z)) (values (W.small.test j).val a z) := by
  rw [contract,← expand_test a z u,vector,map_sum,map_sum,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change conj ((W.coeff g h t d j i).val z) * coordRead W.big i u z = _
  rw [W.coeff_in g h _ _ _ _ z.property,starRingEnd_self_apply,
    W.small.test_values,map_smulₛₗ,Complex.conj_ofReal,smul_eq_mul,
    map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,amplitude]
  let x := a.val.e.symm z
  rw [show coordRead W.big i u z = (W.big.val x : ℂ) * coord i (values u.val a z) from rfl]
  linear_combination (factor g a.val.e z : ℂ) * coord i (values u.val a z) *
    entry g h a z (wedgeDir t d (unit i)) (unit j) * W.recover x

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
